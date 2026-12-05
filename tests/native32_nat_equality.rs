use metatron_kernel::{run, verdict::Verdict};
use serde_json::Value;
use std::io::Cursor;

#[test]
fn a_checked_reflexivity_proof_cannot_change_a_nat_index_from_zero_to_successor() {
    // The exported definition "contrast" supplies the type 0 = Nat.succ 0.
    // The final theorem proves 0 = 0. Only its target is replaced.
    let input = include_str!("fixtures/native32-nat-reflexivity.ndjson");
    assert_eq!(run(Cursor::new(input)), Verdict::Accept);
    let mut rows: Vec<Value> = input.lines().map(|s| serde_json::from_str(s).unwrap()).collect();
    let name = rows.iter().find(|r| r["str"]["str"] == "contrast").unwrap()["in"].clone();
    let target = rows.iter().filter_map(|r| r.get("def"))
        .find(|d| d["name"] == name).unwrap()["value"].clone();
    rows.last_mut().unwrap()["thm"]["type"] = target;
    let edited = rows.iter().map(Value::to_string).collect::<Vec<_>>().join("\n");
    assert_eq!(run(Cursor::new(edited)), Verdict::Reject);
}
