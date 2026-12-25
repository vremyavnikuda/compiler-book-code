#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/cells.rs"]
mod cells;

use cells::{run_compiler, three_ways};
use std::process::Output;

fn said(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    )
}

const SCALARS: &str = r#"use std::list;

double(x as int) as int (pure) { return x * 2; }
add(a as int, b as int) as int (pure) { return a + b; }
positive(n as int) as ~int (pure) {
    return n.when { |v| v > 0 };
}
to_word(n as int) as ~string (pure) {
    word as string = "hit";
    return word.when { |s| n % 2 == 1 };
}

twice_u8(x as u8) as u8 (pure) { return x * 2; }
add_u8(a as u8, b as u8) as u8 (pure) { return a + b; }
above_one(n as u8) as ~u8 (pure) {
    return n.when { |v| v > 1 };
}

compose(xs as List<int>) as List<int> (alloc, panic) {
    kept as List<int> = list::filter(xs, positive);
    doubled as List<int> = list::map(kept, double);
    return doubled;
}

fold_chain(xs as List<int>) as int (alloc, panic) {
    mapped as List<int> = list::map(xs, double);
    kept as List<int> = list::filter(mapped, positive);
    return list::fold(kept, 0, add);
}

main() {
    ys as List<int> = list::map([1, 2, 3], double);
    print("map={ys.len()} {ys[0]} {ys[1]} {ys[2]}");
    print("fold={list::fold([1, 2, 3], 0, add)}");
    ks as List<int> = list::filter([-1, 0, 2, 3], positive);
    print("filter={ks.len()} {ks[0]} {ks[1]}");
    ws as List<string> = list::filter_map([1, 2, 3, 4], to_word);
    print("fm={ws.len()} {ws[0]} {ws[1]}");

    raw1 as List<u8> = [1, 2, 3];
    us as List<u8> = list::map(raw1, twice_u8);
    print("umap={us[0]} {us[2]}");
    raw2 as List<u8> = [1, 2, 3];
    zero as u8 = 0;
    print("ufold={list::fold(raw2, zero, add_u8)}");
    raw3 as List<u8> = [0, 1, 2, 3];
    uk as List<u8> = list::filter(raw3, above_one);
    print("ufilter={uk.len()} {uk[0]} {uk[1]}");
    raw4 as List<u8> = [0, 1, 2, 3];
    um as List<u8> = list::filter_map(raw4, above_one);
    print("ufm={um.len()} {um[0]} {um[1]}");

    all_k as List<int> = list::filter([1, 2, 3], positive);
    none_k as List<int> = list::filter([-2, -1], positive);
    all_fm as List<string> = list::filter_map([1, 3], to_word);
    none_fm as List<string> = list::filter_map([2, 4], to_word);
    print("edge={all_k.len()} {none_k.len()} {all_fm.len()} {none_fm.len()}");

    em as List<int> = list::map::<int, int>([], double);
    ef as int = list::fold::<int, int>([], 7, add);
    ek as List<int> = list::filter::<int>([], positive);
    em2 as List<string> =
        list::filter_map::<int, string>([], to_word);
    print("empty={em.len()} {ef} {ek.len()} {em2.len()}");

    chained as List<int> = compose([-2, -1, 0, 1, 2]);
    print("chain={chained.len()} {chained[0]} {chained[1]} {fold_chain([1, 2])}");
}
"#;

#[test]
fn scalar_lists_agree_three_ways() {
    let ran = three_ways(SCALARS, 0);
    let text = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(
        text,
        "map=3 2 4 6\n\
         fold=6\n\
         filter=2 2 3\n\
         fm=2 hit hit\n\
         umap=2 6\n\
         ufold=6\n\
         ufilter=2 2 3\n\
         ufm=2 2 3\n\
         edge=3 0 2 0\n\
         empty=0 7 0 0\n\
         chain=2 2 4 6\n"
    );
}

const OWNING: &str = r#"use std::list;
use std::text;

struct Pack {
    label as string;
    nums as List<int>;
}

struct Acc {
    total as mut int;
    names as mut List<string>;
}

identity(s as string) as string (pure) {
    return s;
}

pack(s as string) as Pack (alloc) {
    n as int = s.len();
    return Pack { label = s, nums = [n] };
}

keep_long(s as string) as ~string (pure) {
    return s.when { |v| v.len() > 1 };
}

keep_pack(s as string) as ~Pack (alloc) {
    n as int = s.len();
    if n <= 1 {
        empty as List<Pack> = [];
        return empty.first();
    }
    return Pack { label = s, nums = [n] };
}

pack_size(p as Pack) as int (pure) {
    return p.label.len() + p.nums.len();
}

keep_rich(p as Pack) as ~Pack (pure) {
    return p.when { |v| v.nums.len() > 0 };
}

sum_inner(xs as List<int>) as int (pure) {
    total as mut int = 0;
    for x in xs {
        total = total + x;
    }
    return total;
}

keep_nonempty(xs as List<int>) as ~List<int> (pure) {
    return xs.when { |v| v.len() > 0 };
}

merge(acc as mut List<int>, inner as List<int>) as List<int> (alloc) {
    for value in inner {
        acc.push(value);
    }
    return acc;
}

cat(acc as string, item as string) as string (alloc, panic) {
    left as Ref<string> = acc.ref();
    right as Ref<string> = item.ref();
    return text::concat(left, right);
}

grow(acc as mut List<int>, item as string) as List<int> (alloc) {
    acc.push(item.len());
    return acc;
}

add_name(acc as mut Acc, item as string) as Acc (alloc, panic) {
    acc.names.push(item);
    acc.total = acc.total + 1;
    return acc;
}

main() {
    ss as List<string> = ["a", "bb", "ccc"];
    a as List<string> = list::map(ss, identity);
    print("str_map={a.len()} {a[0]} {a[2]}");

    ps as List<string> = ["x", "yy"];
    b as List<Pack> = list::map(ps, pack);
    print("struct_map={b.len()} {b[0].label} {b[1].label} {b[1].nums.len()}");

    f1 as List<string> = ["a", "bb", "ccc"];
    c as List<string> = list::filter(f1, keep_long);
    print("str_filter={c.len()} {c[0]} {c[1]}");

    fm as List<string> = ["a", "bb", "ccc"];
    d as List<Pack> = list::filter_map(fm, keep_pack);
    print("str_fm={d.len()} {d[0].label} {d[1].label}");

    fm2 as List<string> = ["a", "b"];
    gone as List<Pack> = list::filter_map(fm2, keep_pack);
    print("str_fm_drop={gone.len()}");

    packs as List<Pack> = [
        Pack { label = "one", nums = [1] },
        Pack { label = "two", nums = [2, 3] },
    ];
    sizes as List<int> = list::map(packs, pack_size);
    print("pack_map={sizes[0]} {sizes[1]}");

    packs2 as List<Pack> = [
        Pack { label = "empty", nums = [] },
        Pack { label = "full", nums = [1] },
    ];
    rich as List<Pack> = list::filter(packs2, keep_rich);
    print("pack_filter={rich.len()} {rich[0].label}");

    packs3 as List<Pack> = [
        Pack { label = "a", nums = [] },
        Pack { label = "b", nums = [9] },
    ];
    rich2 as List<Pack> = list::filter_map(packs3, keep_rich);
    print("pack_fm={rich2.len()} {rich2[0].label}");

    nested as List<List<int>> = [[], [1], [2, 3]];
    nested_kept as List<List<int>> = list::filter(
        nested, keep_nonempty
    );
    print("nested_filter={nested_kept.len()} {nested_kept[0].len()} {nested_kept[1].len()}");

    nested2 as List<List<int>> = [[1, 2], [3], []];
    nested_sizes as List<int> = list::map(nested2, sum_inner);
    print("nested_map={nested_sizes[0]} {nested_sizes[1]} {nested_sizes[2]}");

    nested3 as List<List<int>> = [[4], [], [5, 6]];
    flat as List<int> = list::fold(nested3, [], merge);
    print("nested_fold={flat.len()} {flat[0]} {flat[1]} {flat[2]}");

    words as List<string> = ["ab", "c", "de"];
    joined as string = list::fold(words, "", cat);
    print("fold_str={joined}");

    words2 as List<string> = ["ab", "c", "de"];
    lengths as List<int> = list::fold(words2, [], grow);
    print("fold_list={lengths.len()} {lengths[0]} {lengths[1]} {lengths[2]}");

    names as List<string> = ["one", "two"];
    acc as Acc = list::fold(
        names, Acc { total = 0, names = [] }, add_name
    );
    print("fold_struct={acc.names.len()} {acc.total} {acc.names[0]} {acc.names[1]}");

    empty_s as string = list::fold::<string, string>([], "stay", cat);
    print("fold_empty={empty_s}");
}
"#;

#[test]
fn owning_elements_and_fold_accums_agree_three_ways() {
    let ran = three_ways(OWNING, 0);
    let text = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(
        text,
        "str_map=3 a ccc\n\
         struct_map=2 x yy 1\n\
         str_filter=2 bb ccc\n\
         str_fm=2 bb ccc\n\
         str_fm_drop=0\n\
         pack_map=4 5\n\
         pack_filter=1 full\n\
         pack_fm=1 b\n\
         nested_filter=2 1 2\n\
         nested_map=3 3 0\n\
         nested_fold=3 4 5 6\n\
         fold_str=abcde\n\
         fold_list=3 2 1 2\n\
         fold_struct=2 2 one two\n\
         fold_empty=stay\n"
    );
}

const CLOSURES: &str = r#"use std::list;

double_captured(xs as List<int>, factor as int) as List<int>
    (alloc, panic) {
    f as (int) as int (pure) =
        capture(factor) (v as int) as int (pure) {
            return v * factor;
        };
    return list::map(xs, f);
}

fold_captured(xs as List<int>, bias as int) as int (alloc, panic) {
    step as (int, int) as int (pure) = capture(bias) (
        acc as int, item as int,
    ) as int (pure) {
        return acc + item + bias;
    };
    return list::fold(xs, 0, step);
}

filter_captured(xs as List<int>, limit as int) as List<int>
    (alloc, panic) {
    keep as (int) as ~int (pure) =
        capture(limit) (n as int) as ~int (pure) {
            return n.when { |v| v > limit };
        };
    return list::filter(xs, keep);
}

filter_map_captured(
    xs as List<int>, limit as int,
) as List<int> (alloc, panic) {
    keep as (int) as ~int (pure) =
        capture(limit) (n as int) as ~int (pure) {
            return n.when { |v| v > limit };
        };
    return list::filter_map(xs, keep);
}

invoke(f as (int) as int) as int {
    return f(7);
}

sum_call(acc as int, f as (int) as int) as int {
    return acc + f(1);
}

keep_all(f as (int) as int) as ~((int) as int) (pure) {
    return f.when { |g| true };
}

keep_none(f as (int) as int) as ~((int) as int) (pure) {
    return f.when { |g| false };
}

call_positive(f as (int) as int) as ~int {
    return f(2).when { |v| v > 0 };
}

main() {
    dm as List<int> = double_captured([1, 2], 3);
    print("cap_map={dm.len()} {dm[0]} {dm[1]}");
    print("cap_fold={fold_captured([1, 2], 5)}");
    print("cap_filter={filter_captured([1, 2, 3], 1).len()}");
    print("cap_fm={filter_map_captured([1, 2, 3], 1).len()}");

    k1 as int = 10;
    k2 as int = 20;
    funcs as List<(int) as int> = [
        capture(k1) (x as int) as int (pure) { return x + k1; },
        capture(k2) (x as int) as int (pure) { return x + k2; },
    ];
    mapped_f as List<(int) as int> = list::map(
        funcs,
        (f as (int) as int) as ((int) as int) (pure) {
            return f;
        },
    );
    print("closure_map={mapped_f.len()} {mapped_f[0](1)} {mapped_f[1](1)}");

    k3 as int = 3;
    k4 as int = 4;
    funcs2 as List<(int) as int> = [
        capture(k3) (x as int) as int (pure) { return x + k3; },
        capture(k4) (x as int) as int (pure) { return x + k4; },
    ];
    kept_f as List<(int) as int> = list::filter(funcs2, keep_all);
    print("closure_filter={kept_f.len()} {kept_f[0](1)} {kept_f[1](1)}");

    k5 as int = 5;
    funcs3 as List<(int) as int> = [
        capture(k5) (x as int) as int (pure) { return x + k5; },
    ];
    gone_f as List<(int) as int> = list::filter(funcs3, keep_none);
    print("closure_drop={gone_f.len()}");

    k6 as int = 5;
    k7 as int = -5;
    funcs4 as List<(int) as int> = [
        capture(k6) (x as int) as int (pure) { return x + k6; },
        capture(k7) (x as int) as int (pure) { return x + k7; },
    ];
    values as List<int> = list::filter_map(funcs4, call_positive);
    print("closure_fm={values.len()} {values[0]}");

    k8 as int = 5;
    funcs5 as List<(int) as int> = [
        capture(k8) (x as int) as int (pure) { return x + k8; },
    ];
    print("closure_fold={list::fold(funcs5, 0, sum_call)}");

    k9 as int = 2;
    funcs6 as List<(int) as int> = [
        capture(k9) (x as int) as int (pure) { return x + k9; },
    ];
    vals as List<int> = list::map(funcs6, invoke);
    print("closure_invoke={vals[0]}");

    base as int = 1;
    init_fn as (int) as int =
        capture(base) (x as int) as int (pure) { return x + base; };
    composed as (int) as int = list::fold(
        [2, 3],
        init_fn,
        (prev as (int) as int, delta as int) as ((int) as int) {
            return capture(prev, delta) (x as int) as int {
                return prev(x) + delta;
            };
        },
    );
    print("closure_acc={composed(10)}");
}
"#;

#[test]
fn closures_and_closure_lists_agree_three_ways() {
    let ran = three_ways(CLOSURES, 0);
    let text = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(
        text,
        "cap_map=2 3 6\n\
         cap_fold=13\n\
         cap_filter=2\n\
         cap_fm=2\n\
         closure_map=2 11 21\n\
         closure_filter=2 4 5\n\
         closure_drop=0\n\
         closure_fm=1 7\n\
         closure_fold=6\n\
         closure_invoke=9\n\
         closure_acc=16\n"
    );
}

#[test]
fn panics_inside_callbacks_agree_three_ways() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "map",
            r#"use std::list;
boom(x as int) as int (pure) { return 10 / x; }
main() {
    xs as List<int> = [1, 0, 2];
    ys as List<int> = list::map(xs, boom);
    print("{ys.len()}");
}
"#,
            "DivisionByZero",
        ),
        (
            "fold",
            r#"use std::list;
drain(acc as int, item as int) as int (pure) { return acc / item; }
main() {
    xs as List<int> = [1, 2, 0, 4];
    print("{list::fold(xs, 8, drain)}");
}
"#,
            "DivisionByZero",
        ),
        (
            "filter",
            r#"use std::list;
boom(n as int) as ~int (panic) {
    _q as int = n.div(n).or_stop("mid");
    return n.when { |v| v > 0 };
}
main() {
    xs as List<int> = [1, 0, 3];
    ys as List<int> = list::filter(xs, boom);
    print("{ys.len()}");
}
"#,
            "ExpectationFailed",
        ),
        (
            "filter_map",
            r#"use std::list;
boom(n as int) as ~int (pure) {
    _q as int = 10 / n;
    return n.when { |v| v > 0 };
}
main() {
    xs as List<int> = [1, 0, 2];
    ys as List<int> = list::filter_map(xs, boom);
    print("{ys.len()}");
}
"#,
            "DivisionByZero",
        ),
    ];
    for (name, source, reason) in cases {
        let ran = three_ways(source, 101);
        let text = String::from_utf8_lossy(&ran.stderr);
        assert!(text.contains(reason), "{name}: {text}");
        assert!(text.contains("runtime trap"), "{name}: {text}");
    }
}

const CONTRACT_CALLBACKS: &str = r#"use std::list;

pass(x as int) as int (pure) { return x; }
add(a as int, b as int) as int (pure) { return a + b; }
keep(n as int) as ~int (pure) { return n.when { |v| v > 0 }; }
to_word(n as int) as ~string (pure) {
    word as string = "hit";
    return word.when { |s| n > 0 };
}
log_int(x as int) as int (io, panic) { print(x); return x; }
log_add(a as int, b as int) as int (io, panic) {
    print(b);
    return a + b;
}
log_keep(n as int) as ~int (io, panic) {
    print(n);
    return n.when { |v| v > 0 };
}
log_word(n as int) as ~string (io, panic) {
    print(n);
    word as string = "hit";
    return word.when { |s| n > 0 };
}
"#;

const CONTRACTS_GOOD_BODY: &str = r#"
pure_fold(xs as List<int>) as int (pure) {
    return list::fold(xs, 0, add);
}

noalloc_fold(xs as List<int>) as int (no_alloc) {
    return list::fold(xs, 0, add);
}

alloc_map(xs as List<int>) as List<int> (alloc, panic) {
    return list::map(xs, pass);
}

alloc_filter(xs as List<int>) as List<int> (alloc, panic) {
    return list::filter(xs, keep);
}

alloc_fm(xs as List<int>) as List<string> (alloc, panic) {
    return list::filter_map(xs, to_word);
}

io_map(xs as List<int>) as List<int> (alloc, io, panic) {
    return list::map(xs, log_int);
}

io_filter(xs as List<int>) as List<int> (alloc, io, panic) {
    return list::filter(xs, log_keep);
}

io_fm(xs as List<int>) as List<string> (alloc, io, panic) {
    return list::filter_map(xs, log_word);
}

io_fold(xs as List<int>) as int (io, panic) {
    return list::fold(xs, 0, log_add);
}

main() {
    xs as List<int> = [1, 2];
    print("{pure_fold(xs)}");
}
"#;

fn bad_hof(
    function: &str,
    result: &str,
    callback: &str,
    contract: &str,
) -> String {
    format!(
        "{CONTRACT_CALLBACKS}\n\
         bad(xs as List<int>) as {result} ({contract}) {{\n\
             return list::{function}(xs, {callback});\n\
         }}\n\
         main() {{}}\n"
    )
}

#[test]
fn contracts_hold_at_the_std_list_boundary() {
    let good = format!("{CONTRACT_CALLBACKS}{CONTRACTS_GOOD_BODY}");
    let out = run_compiler("check", &good);
    assert!(out.status.success(), "{}", said(&out));

    let fold_cases: &[(&str, &str, &str)] = &[
        (
            "io",
            "log_add(a as int, b as int) as int (io, panic) { \
             print(b); return a + b; }",
            "`io`",
        ),
        (
            "bare",
            "bare(a as int, b as int) as int (panic) { \
             return a + b; }",
            "`write`",
        ),
        (
            "empty",
            "empty_step(a as int, b as int) as int () { return a; }",
            "`write`",
        ),
    ];
    for (label, decl, expected_fact) in fold_cases {
        let cb_name = decl.split('(').next().unwrap();
        let src = format!(
            "use std::list;\n{decl}\n\
             bad(xs as List<int>) as int (pure) {{\n\
                 return list::fold(xs, 0, {cb_name});\n\
             }}\nmain() {{}}\n"
        );
        let out = run_compiler("check", &src);
        let text = said(&out);
        assert!(!out.status.success(), "{label}: {text}");
        assert!(text.contains("E6002"), "{label}: {text}");
        assert!(text.contains(expected_fact), "{label}: {text}");
        assert!(
            text.contains("path: bad → std::list::fold"),
            "{label}: {text}"
        );
    }

    let alloc_cases: &[(&str, &str, &str)] = &[
        ("map", "List<int>", "pass"),
        ("filter", "List<int>", "keep"),
        ("filter_map", "List<string>", "to_word"),
    ];
    for (function, result, callback) in alloc_cases {
        for contract in ["pure", "no_alloc"] {
            let source = bad_hof(function, result, callback, contract);
            let out = run_compiler("check", &source);
            let text = said(&out);
            assert!(
                !out.status.success(),
                "{function}/{contract}: {text}"
            );
            assert!(text.contains("E6002"), "{function}/{contract}: {text}");
            assert!(
                text.contains("`alloc`"),
                "{function}/{contract}: {text}"
            );
            assert!(
                text.contains(&format!(
                    "path: bad → std::list::{function}"
                )),
                "{function}/{contract}: {text}"
            );
            if *function == "filter" {
                assert!(!text.contains("std::list::filter_map"), "{text}");
            }
        }
    }

    let io_cases: &[(&str, &str, &str)] = &[
        ("map", "List<int>", "log_int"),
        ("filter", "List<int>", "log_keep"),
        ("filter_map", "List<string>", "log_word"),
    ];
    for (function, result, callback) in io_cases {
        let declared =
            bad_hof(function, result, callback, "alloc, panic");
        let out = run_compiler("check", &declared);
        let text = said(&out);
        assert!(!out.status.success(), "{function}: {text}");
        assert!(text.contains("E6001"), "{function}: {text}");
        assert!(text.contains("`io`"), "{function}: {text}");
        assert!(
            text.contains(&format!(
                "path: bad → std::list::{function}"
            )),
            "{function}: {text}"
        );

        let pure = bad_hof(function, result, callback, "pure");
        let out = run_compiler("check", &pure);
        let text = said(&out);
        assert!(!out.status.success(), "{function}/pure: {text}");
        assert!(text.contains("E6002"), "{function}/pure: {text}");
        assert!(text.contains("`io`"), "{function}/pure: {text}");
    }

    for (function, body) in [
        (
            "filter",
            "keep_copy(s as string) as ~string (alloc) {\n\
                 return s.copy().when { |v| v.len() > 0 };\n\
             }\n\
             bad(xs as List<string>) as List<string> (pure) {\n\
                 return list::filter(xs, keep_copy);\n\
             }",
        ),
        (
            "map",
            "copy_str(s as string) as string (alloc) {\n\
                 return s.copy();\n\
             }\n\
             bad(xs as List<string>) as List<string> (pure) {\n\
                 return list::map(xs, copy_str);\n\
             }",
        ),
    ] {
        let src = format!("use std::list;\n{body}\nmain() {{}}\n");
        let out = run_compiler("check", &src);
        let text = said(&out);
        assert!(!out.status.success(), "{function}: {text}");
        assert_eq!(
            text.matches("contract `no_alloc`").count(),
            1,
            "{function}: {text}"
        );
        assert_eq!(
            text.matches("`write`").count(),
            1,
            "{function}: {text}"
        );
    }

    let undeclared_alloc = r#"use std::list;
copy_str(s as string) as string (alloc) { return s.copy(); }
bad(xs as List<string>) as List<string> (panic) {
    return list::map(xs, copy_str);
}
main() {}
"#;
    let out = run_compiler("check", undeclared_alloc);
    let text = said(&out);
    assert!(!out.status.success(), "{text}");
    assert_eq!(
        text.matches("effect `alloc` is not declared").count(),
        1,
        "{text}"
    );
}

const SPECIALIZATIONS: &str = r#"use std::list;

pass(x as int) as int (pure) { return x; }
add(a as int, b as int) as int (pure) { return a + b; }
keep(n as int) as ~int (pure) { return n.when { |v| v > 0 }; }
log_int(x as int) as int (io, panic) { print(x); return x; }
log_add(a as int, b as int) as int (io, panic) {
    print(b);
    return a + b;
}
log_keep(n as int) as ~int (io, panic) {
    print(n);
    return n.when { |v| v > 0 };
}

main() {
    am as List<int> = list::map([1], pass);
    bm as List<int> = list::map([2], log_int);
    cf as int = list::fold([1], 0, add);
    df as int = list::fold([2], 0, log_add);
    ek as List<int> = list::filter([1], keep);
    fk as List<int> = list::filter([2], log_keep);
    gm as List<int> = list::filter_map([1], keep);
    hm as List<int> = list::filter_map([2], log_keep);
    print("{am.len()} {bm.len()} {cf} {df} {ek.len()} {fk.len()} {gm.len()} {hm.len()}");
}
"#;

fn defines_for(ir: &str, name: &str) -> Vec<String> {
    ir.lines()
        .filter(|line| line.starts_with("define"))
        .filter(|line| line.contains(name))
        .map(|line| line.to_string())
        .collect()
}

#[test]
fn one_machine_copy_per_std_list_function() {
    let ran = three_ways(SPECIALIZATIONS, 0);
    assert_eq!(
        String::from_utf8_lossy(&ran.stdout),
        "2\n2\n2\n2\n1 1 1 2 1 1 1 1\n"
    );

    let out = run_compiler("llvm", SPECIALIZATIONS);
    assert!(out.status.success(), "{}", said(&out));
    let ir = String::from_utf8_lossy(&out.stdout).to_string();
    for name in [
        "@\"std::list::map<",
        "@\"std::list::fold<",
        "@\"std::list::filter<",
        "@\"std::list::filter_map<",
    ] {
        let copies = defines_for(&ir, name);
        assert_eq!(copies.len(), 1, "{name}: {copies:#?}");
    }
}

#[test]
fn consuming_the_source_after_a_hof_is_refused() {
    let cases: &[(&str, &str)] = &[
        (
            "map",
            r#"use std::list;
double(x as int) as int (pure) { return x * 2; }
main() {
    xs as List<int> = [1, 2];
    ys as List<int> = list::map(xs, double);
    print("{xs.len()} {ys.len()}");
}
"#,
        ),
        (
            "fold",
            r#"use std::list;
add(a as int, b as int) as int (pure) { return a + b; }
main() {
    xs as List<int> = [1, 2];
    n as int = list::fold(xs, 0, add);
    print("{xs.len()} {n}");
}
"#,
        ),
        (
            "filter",
            r#"use std::list;
keep(n as int) as ~int (pure) { return n.when { |v| v > 0 }; }
main() {
    xs as List<int> = [1, 2];
    ys as List<int> = list::filter(xs, keep);
    print("{xs.len()} {ys.len()}");
}
"#,
        ),
        (
            "filter_map",
            r#"use std::list;
keep(n as int) as ~int (pure) { return n.when { |v| v > 0 }; }
main() {
    xs as List<int> = [1, 2];
    ys as List<int> = list::filter_map(xs, keep);
    print("{xs.len()} {ys.len()}");
}
"#,
        ),
    ];
    for (name, source) in cases {
        let out = run_compiler("check", source);
        let text = said(&out);
        assert!(!out.status.success(), "{name}: {text}");
        assert!(text.contains("E5001"), "{name}: {text}");
        assert!(text.contains("value was moved"), "{name}: {text}");
    }
}
