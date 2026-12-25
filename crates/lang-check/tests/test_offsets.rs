use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;

use lang_check::{Layout, Size};

fn layout_of(src: &str) -> (Layout, lang_tree::Program) {
    let file = SourceFile::new(0, "offsets", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    (Layout::new(&program), program)
}

fn places(src: &str, name: &str) -> Vec<(String, u64, Size)> {
    let (layout, _) = layout_of(src);
    let ty = layout.resolve(name).expect("тип объявлен");
    layout
        .offsets(&ty)
        .expect("у объявленного типа есть поля")
        .into_iter()
        .map(|p| (p.field, p.at, p.size))
        .collect()
}

#[test]
fn fields_lie_in_the_order_they_were_declared() {
    let out = places(
        "entity Order {
             id as int;
             paid as bool;
             tag as int;
         }
         main() { print(\"готово\"); }",
        "Order",
    );
    assert_eq!(
        out,
        vec![
            ("id".to_string(), 0, Size::Fixed(8)),
            ("paid".to_string(), 8, Size::Fixed(1)),
            ("tag".to_string(), 9, Size::Fixed(8)),
        ]
    );
}

#[test]
fn an_optional_field_costs_a_byte_of_presence() {
    let out = places(
        "entity Node {
             next as mut ~Node;
             tag as int;
         }
         main() { print(\"готово\"); }",
        "Node",
    );
    assert_eq!(out[0].2, Size::Fixed(9));
    assert_eq!(out[1].1, 9);
}

#[test]
fn the_count_stops_at_the_first_field_measured_by_value() {
    let out = places(
        "entity Card {
             id as int;
             title as string;
             tag as int;
         }
         main() { print(\"готово\"); }",
        "Card",
    );
    assert_eq!(out.len(), 2, "{out:?}");
    assert_eq!(out[1].2, Size::Dynamic);
}

#[test]
fn a_list_field_is_a_handle_and_does_not_stop_the_count() {
    let out = places(
        "entity Basket {
             lines as mut List<int>;
             tag as int;
         }
         main() { print(\"готово\"); }",
        "Basket",
    );
    assert_eq!(out[0].2, Size::Fixed(8), "ручка, а не содержимое");
    assert_eq!(out[1].1, 8);
}

#[test]
fn a_struct_field_takes_the_sum_of_its_own_fields() {
    let out = places(
        "struct Pair { a as int; b as int; }
         entity Holder { pair as Pair; tag as int; }
         main() { print(\"готово\"); }",
        "Holder",
    );
    assert_eq!(out[0].2, Size::Fixed(16), "значение лежит целиком");
    assert_eq!(out[1].1, 16);
}
