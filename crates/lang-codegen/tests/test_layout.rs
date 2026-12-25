use lang_codegen::{
    Inner, Kind, Shape, VariantCase, kind_size, offsets,
};

fn shape(name: &str, fields: &[Kind]) -> Shape {
    Shape {
        name: name.to_string(),
        fields: fields.to_vec(),
        field_names: Vec::new(),
        variants: Vec::new(),
        payload_bytes: 0,
        forms: Vec::new(),
        boxed: Vec::new(),
        held: lang_codegen::Held::Flat,
    }
}

#[test]
fn a_packed_record_lays_out_exactly_as_our_model_says() {
    let out = offsets(&shape(
        "Order",
        &[
            Kind::Int {
                bits: 64,
                signed: true,
            },
            Kind::Bool,
            Kind::Int {
                bits: 64,
                signed: true,
            },
        ],
    ), &[])
    .expect("три скаляра укладываются");
    assert_eq!(out, vec![0, 8, 9]);
}

#[test]
fn a_handle_takes_eight_bytes_like_the_model_promised() {
    let out = offsets(&shape(
        "Basket",
        &[
            Kind::Handle,
            Kind::Int {
                bits: 64,
                signed: true,
            },
        ],
    ), &[])
    .expect("ручка и целое укладываются");
    assert_eq!(out, vec![0, 8]);
}

#[test]
fn narrow_fields_do_not_pad_each_other() {
    let out = offsets(&shape(
        "Flags",
        &[
            Kind::Bool,
            Kind::Bool,
            Kind::Bool,
            Kind::Int {
                bits: 8,
                signed: true,
            },
        ],
    ), &[])
    .expect("четыре узких поля");
    assert_eq!(out, vec![0, 1, 2, 3]);
}

#[test]
fn an_optional_adds_one_byte_of_presence() {
    let out = offsets(&shape(
        "Slot",
        &[
            Kind::Int {
                bits: 64,
                signed: true,
            },
            Kind::Maybe(Inner::Int {
                bits: 64,
                signed: true,
            }),
            Kind::Bool,
        ],
    ), &[])
    .expect("необязательное целое укладывается");
    assert_eq!(out, vec![0, 8, 17]);
}

#[test]
fn a_decimal_takes_twenty_bytes_like_the_model() {
    let price = shape("Price", &[Kind::Decimal, Kind::Bool]);
    let out = offsets(&price, &[]).expect("десятичное укладывается");
    assert_eq!(out, vec![0, 20]);
}

#[test]
fn a_variant_tag_is_one_byte_and_a_lone_variant_has_none() {
    let int = Kind::Int {
        bits: 64,
        signed: true,
    };
    let case = |name: &str, fields: &[Kind]| VariantCase {
        name: name.to_string(),
        fields: fields.to_vec(),
        field_names: vec!["n".to_string(); fields.len()],
        payload_size: 8 * fields.len() as u32,
        forms: Vec::new(),
        boxed: vec![false; fields.len()],
    };
    let mut two = shape("Choice", &[]);
    two.variants = vec![case("None", &[]), case("Some", &[int])];
    two.payload_bytes = 8;
    let mut one = shape("Only", &[]);
    one.variants = vec![case("Some", &[int])];
    one.payload_bytes = 8;
    let shapes = [two, one];
    let holder = shape(
        "Holder",
        &[Kind::Variant(0), Kind::Variant(1), Kind::Bool],
    );
    let out =
        offsets(&holder, &shapes).expect("варианты укладываются");
    assert_eq!(out, vec![0, 9, 17]);
}

#[test]
fn the_tag_widens_past_256_and_past_65536_variants() {
    let int = Kind::Int {
        bits: 64,
        signed: true,
    };
    let widened = |count: usize| {
        let mut many = shape("Many", &[]);
        many.variants = (0..count)
            .map(|n| VariantCase {
                name: format!("V{n}"),
                fields: vec![int],
                field_names: vec!["n".to_string()],
                payload_size: 8,
                forms: Vec::new(),
                boxed: vec![false],
            })
            .collect();
        many.payload_bytes = 8;
        let shapes = [many];
        let holder = shape("Holder", &[Kind::Variant(0), Kind::Bool]);
        let laid = offsets(&holder, &shapes);
        let out = laid.expect("перечисление укладывается");
        let size = kind_size(Kind::Variant(0), &shapes);
        assert_eq!(out[1], u64::from(size), "{count}");
        out
    };
    assert_eq!(widened(256), vec![0, 9]);
    assert_eq!(widened(257), vec![0, 10]);
    assert_eq!(widened(65_536), vec![0, 10]);
    assert_eq!(widened(65_537), vec![0, 12]);
}

#[test]
fn a_field_without_a_layout_refuses_and_names_its_place() {
    let card = shape(
        "Card",
        &[
            Kind::Int {
                bits: 64,
                signed: true,
            },
            Kind::Other,
        ],
    );
    let refused =
        offsets(&card, &[]).expect_err("строка не укладывается");
    assert_eq!(refused.name, "Card");
    assert!(refused.why.contains("field 2"), "{refused:?}");
}
