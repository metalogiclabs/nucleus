use metatron_kernel::{run, verdict::Verdict};
use serde_json::Value;
use std::io::Cursor;

#[test]
fn migrated_projection_permission_is_checked_at_declaration_roots() {
    for (input, used) in [
        (include_str!("fixtures/native32-projection-permission/used.ndjson"), true),
        (include_str!("fixtures/native32-projection-permission/unused.ndjson"), false),
    ] {
        let original: Vec<Value> = input.lines().map(|line| serde_json::from_str(line).unwrap()).collect();
        let name = original.iter().find(|row| row["str"]["str"] == "Cell").unwrap()["in"].clone();
        for allowed in [false, true] {
            let mut rows = original.clone();
            for row in &mut rows {
                if let Some(types) = row.pointer_mut("/inductive/types").and_then(Value::as_array_mut) {
                    for ty in types {
                        if ty["name"] == name {
                            ty["hasProjections"] = allowed.into();
                            ty["hasEta"] = allowed.into();
                        }
                    }
                }
            }
            let input = rows.iter().map(Value::to_string).collect::<Vec<_>>().join("\n");
            let expected = if used && !allowed { Verdict::Reject } else { Verdict::Accept };
            assert_eq!(run(Cursor::new(input)), expected);
        }
    }
}
