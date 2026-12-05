use serde_json::Value;
use std::{collections::HashMap, io::Write, process::{Command, Stdio}};

fn verdict(input: &str) -> i32 {
    let flags: HashMap<String, String> =
        serde_json::from_str(include_str!("../arena-flags.json")).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_metatron-kernel"));
    for (key, _) in std::env::vars_os() {
        if key.to_string_lossy().starts_with("NUCLEUS_")
            || key.to_string_lossy().starts_with("METATRON_") {
            command.env_remove(key);
        }
    }
    let mut child = command.envs(flags).stdin(Stdio::piped())
        .stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(input.as_bytes()).unwrap();
    child.wait_with_output().unwrap().status.code().unwrap()
}

fn alternate_receiver(input: &str, chosen: &str, alternate: &str) -> String {
    let mut rows: Vec<Value> = input.lines().map(|line| serde_json::from_str(line).unwrap()).collect();
    let find_name = |name: &str| rows.iter()
        .find(|row| row["str"]["str"] == name).unwrap()["in"].clone();
    let chosen = find_name(chosen);
    let alternate = find_name(alternate);
    let value = rows.iter().filter_map(|row| row.get("def"))
        .find(|definition| definition["name"] == alternate).unwrap()["value"].clone();
    let definition = rows.iter_mut().filter_map(|row| row.get_mut("def"))
        .find(|definition| definition["name"] == chosen).unwrap();
    definition["value"] = value;
    rows.iter().map(Value::to_string).collect::<Vec<_>>().join("\n")
}

#[test]
fn conjunction_reconstruction_retains_projection_types() {
    let input = include_str!("fixtures/native32-receiver-types/and-eta.ndjson");
    assert_eq!(verdict(input), 0);
}

#[test]
fn different_proofs_of_the_same_proposition_are_convertible() {
    let input = include_str!("fixtures/native32-receiver-types/proofs.ndjson");
    assert_eq!(verdict(input), 0);
    let changed = alternate_receiver(input, "chosenProof", "alternateProof");
    assert_eq!(verdict(&changed), 0);
}

#[test]
fn projected_data_from_unrelated_receivers_stays_unproved() {
    let input = include_str!("fixtures/native32-receiver-types/data.ndjson");
    assert_eq!(verdict(input), 0);
    let changed = alternate_receiver(input, "chosen", "alternate");
    assert_ne!(verdict(&changed), 0);
}
