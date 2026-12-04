use metatron_kernel::{run, verdict::Verdict};
use serde_json::{json, Value};
use std::io::Cursor;

const SOURCE: &str = include_str!("fixtures/native32-migrated-quotient.ndjson");

#[test]
fn migrated_quotient_requires_the_complete_well_typed_package_and_known_profile() {
    assert_eq!(run(Cursor::new(SOURCE)), Verdict::Accept);
    let rows: Vec<Value> = SOURCE.lines().map(|line| serde_json::from_str(line).unwrap()).collect();
    let roles: Vec<_> = rows.iter().enumerate()
        .filter_map(|(i, r)| r.get("quot").map(|_| i)).collect();
    assert_eq!(roles.len(), 4);
    for tag in ["unknown-source", "incomplete", "wrong-role", "wrong-type", "wrong-owner", "missing-equality"] {
        let mut edited = rows.clone();
        match tag {
            "unknown-source" => edited[0]["meta"]["lean"]["githash"] = json!("0".repeat(40)),
            "incomplete" => edited.truncate(roles[3]),
            "wrong-role" => edited[roles[1]]["quot"]["kind"] = json!("lift"),
            "wrong-type" => edited[roles[3]]["quot"]["type"] = rows[roles[0]]["quot"]["type"].clone(),
            "wrong-owner" => edited[roles[1]]["quot"]["name"] = rows[roles[0]]["quot"]["name"].clone(),
            "missing-equality" => edited.retain(|row| row.get("inductive").is_none()),
            _ => unreachable!(),
        }
        let input = edited.iter().map(Value::to_string).collect::<Vec<_>>().join("\n") + "\n";
        assert_eq!(run(Cursor::new(input)), Verdict::Unknown, "{tag}");
    }
}
