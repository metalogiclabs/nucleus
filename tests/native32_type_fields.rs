use metatron_kernel::{run, verdict::Verdict};
use serde_json::Value;
use std::io::Cursor;

#[test]
fn identity_between_selected_type_fields_requires_convertible_types() {
    // A and B are independently declared type constants. Their unused fields differ.
    let input = include_str!("fixtures/native32-type-field.ndjson");
    assert_eq!(run(Cursor::new(input)), Verdict::Accept);
    let mut rows: Vec<Value> = input.lines().map(|s| serde_json::from_str(s).unwrap()).collect();
    let name = |label| rows.iter().find(|r| r["str"]["str"] == label).unwrap()["in"].clone();
    let alternate = name("alternate");
    let selected = name("selectedRight");
    let other = rows.iter().filter_map(|r| r.get("def"))
        .find(|d| d["name"] == alternate).unwrap()["value"].clone();
    let declaration = rows.iter_mut().filter_map(|r| r.get_mut("def"))
        .find(|d| d["name"] == selected).unwrap();
    declaration["value"] = other;
    let edited = rows.iter().map(Value::to_string).collect::<Vec<_>>().join("\n");
    assert_eq!(run(Cursor::new(edited)), Verdict::Reject);
}
