#[path = "support/cells.rs"]
mod cells;

use cells::{run_compiler, three_ways};

const PROBE: &str =
    include_str!("../../../probes/55_generic_make_state_ok.lang");

#[test]
fn state_and_optional_state_agree_across_backends() {
    let out = three_ways(PROBE, 0);
    assert_eq!(
        out.stdout,
        b"1 hi 2 bye\n3 yes 4 ok\nfalse false false false\n",
    );
}

const SPECIALIZATIONS: &str = r#"use std::pool;

struct Box<T> {
    value as T;
    tag as int = 7;

    make(v as T) as State {
        State { value = v }
    }

    marked() as int {
        return state.tag;
    }

    renewed(v as T) as State {
        return Box(v);
    }
}

entity Object<T> {
    value as T;
    tag as int = 8;

    make(v as T) as State {
        State { value = v }
    }

    marked() as int {
        return state.tag;
    }

    renewed(v as T) as State {
        return Object::<T>(v);
    }
}

struct Pair<A, B> {
    first as Box<A>;
    second as B;
    label as string = "pair";
    items as List<B> = [];
    names as Map<string, A>;

    make(a as A, b as B, names as Map<string, A>) as State {
        State { first = Box(a), second = b, names = names }
    }
}

struct PlainPair {
    left as int;
    right as string;
}

struct Unit<T> {
    make(v as T) as ~State {
        return State { };
    }

    mark() as int {
        return 1;
    }
}

wrap<T>(x as T) as Box<T> {
    return Box(x);
}

wrap_explicit<T>(x as T) as Box<T> {
    return Box::<T>(x);
}

object<T>(x as T) as Object<T> {
    return Object(x);
}

object_explicit<T>(x as T) as Object<T> {
    return Object::<T>(x);
}

pass<A, B>(x as Pair<A, B>) as Pair<A, B> {
    return x;
}

main() {
    a as Box<int> = Box::<int>(1);
    b as Box<string> = wrap("hi");
    c as Box<List<int>> = Box([1, 2]);
    d as Object<int> = object(2);
    e as Object<string> = object_explicit("bye");
    print("{a.value} {b.value} {c.value.len()} {d.value} {e.value}");
    print("{b.tag} {b.marked()} {e.tag} {e.marked()}");
    renewed as Box<int> = a.renewed(6);
    other as Object<string> = e.renewed("new");
    print("{renewed.value} {other.value}");

    names as mut Map<string, string> = Map();
    names["key"] = "value";
    p as Pair<string, int> = pass(Pair("inside", 3, names));
    print("{p.first.value} {p.second} {p.label} {p.items.len()}");
    names_view as Ref<Map<string, string>> = p.names.ref();
    size as int = names_view.get("key").then { |v| v.len() }.or(0);
    print("{size}");

    empty as Map<string, int> = Map();
    small as Pair<int, string> = Pair(4, "small", empty);
    nested as Box<Pair<int, string>> = wrap_explicit(small);
    raw as Box<PlainPair> = Box(PlainPair { left = 5, right = "raw" });
    print("{nested.value.first.value} {nested.value.second}");
    print("{raw.value.left} {raw.value.right}");

    slots as mut pool::Pool<string> = pool::Pool();
    h as pool::Handle<string> = slots.insert("slot").or_stop("пул");
    print("{slots.has(h.duplicate())} {slots.len()}");
    slots.remove(h).or_stop("пул")~;
    print("{slots.len()}");

    u as ~Unit<int> = Unit(1);
    uv as int = u.then { |x| x.mark() }.or(0);
    print("{uv}");
}
"#;

#[test]
fn specialized_constructors_preserve_values_and_ownership() {
    let llvm = run_compiler("llvm", SPECIALIZATIONS);
    assert!(llvm.status.success(), "{llvm:?}");

    let out = three_ways(SPECIALIZATIONS, 0);
    assert_eq!(
        out.stdout,
        b"1 hi 2 2 bye\n7 7 8 8\n6 new\ninside 3 pair 0\n5\n\
4 small\n5 raw\ntrue 1\n0\n1\n",
    );
}
