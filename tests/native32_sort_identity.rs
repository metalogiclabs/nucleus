use serde_json::{json, Value};
use std::{
    collections::HashMap,
    io::Write,
    process::{Command, Stdio},
};

const SOURCE: &str = include_str!("fixtures/native32-sort-identity.ndjson");

fn verdict(input: &[u8]) -> i32 {
    let flags: HashMap<String, String> =
        serde_json::from_str(include_str!("../arena-flags.json")).unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_metatron-kernel"));
    for (key, _) in std::env::vars_os() {
        if key.to_string_lossy().starts_with("NUCLEUS_") || key.to_string_lossy().starts_with("METATRON_") {
            cmd.env_remove(key);
        }
    }
    let mut child = cmd.envs(flags).stdin(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(input).unwrap();
    child.wait().unwrap().code().unwrap()
}

#[test]
fn sort_identity_uses_the_definition_and_the_instantiated_universe() {
    assert_eq!(verdict(SOURCE.as_bytes()), 0);
    // Export indices in this frozen fixture identify the alias name, its lambda,
    // its use in the final family, and that family's only computation rule.
    let cases = [
        (Some(("in", 297)), "/str/str", json!("AnUnseenSortIdentity"), 0),
        (Some(("ie", 1261)), "/const/us", json!([]), 1),
        (Some(("ie", 1261)), "/const/us", json!([0]), 2),
        (Some(("ie", 1258)), "/lam/body", json!(1257), 2),
        (None, "/inductive/recs/0/rules/0/nfields", json!(2), 1),
    ];
    for (id, pointer, replacement, expected) in cases {
        let mut rows: Vec<Value> = SOURCE.lines().map(|line| serde_json::from_str(line).unwrap()).collect();
        let row = match id {
            Some((k, n)) => rows.iter_mut().find(|r| r.get(k).and_then(Value::as_u64) == Some(n)).unwrap(),
            None => rows.last_mut().unwrap(),
        };
        *row.pointer_mut(pointer).unwrap() = replacement;
        let mut input = Vec::new();
        for row in rows {
            serde_json::to_writer(&mut input, &row).unwrap();
            input.push(b'\n');
        }
        assert_eq!(verdict(&input), expected, "{id:?} {pointer}");
    }
}
