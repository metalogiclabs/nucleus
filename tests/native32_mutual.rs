use metatron_kernel::{run, verdict::Verdict};
use serde_json::Value;
use std::io::Cursor;

fn verdict(rows: &[Value]) -> Verdict {
    let bytes = rows.iter().map(Value::to_string).collect::<Vec<_>>().join("\n");
    run(Cursor::new(bytes))
}

#[test]
fn both_recursive_eliminators_are_required() {
    let input = include_str!("fixtures/native32-mutual-forest.ndjson");
    assert_eq!(run(Cursor::new(input)), Verdict::Accept);
    let rows: Vec<Value> = input.lines().map(|line| serde_json::from_str(line).unwrap()).collect();
    let last = rows.len()-1;
    let mut reversed = rows.clone();
    reversed[last]["inductive"]["recs"].as_array_mut().unwrap().reverse();
    assert_eq!(verdict(&reversed), Verdict::Accept);
    for owner in 0..2 {
        let mut edited = rows.clone();
        let rules = edited[last]["inductive"]["recs"][owner]["rules"].as_array_mut().unwrap();
        let rhs = rules[0]["rhs"].clone();
        rules[1]["rhs"] = rhs;
        assert_ne!(verdict(&edited), Verdict::Accept);
    }
}

#[test]
fn nullary_mutual_admission_requires_eta_disabled_for_both_members() {
    let input = include_str!("fixtures/native32-mutual-nullary.ndjson");
    let mut rows: Vec<Value> = input.lines().map(|line| serde_json::from_str(line).unwrap()).collect();
    let last = rows.len()-1;
    for left in [false, true] {
        for right in [false, true] {
            rows[last]["inductive"]["types"][0]["hasEta"] = left.into();
            rows[last]["inductive"]["types"][1]["hasEta"] = right.into();
            assert_eq!(verdict(&rows) == Verdict::Accept, !left && !right);
        }
    }
}
