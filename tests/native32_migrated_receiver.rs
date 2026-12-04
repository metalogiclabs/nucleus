use metatron_kernel::{run, verdict::Verdict};
use std::io::Cursor;

#[test]
fn migrated_receiver_uses_the_reconstructed_family() {
    let input = include_str!("fixtures/native32-migrated-receiver.ndjson");
    assert_eq!(run(Cursor::new(input)), Verdict::Accept);
    let unsupported = input.replace("3158840ce555275ad679a47fd224d887b45d3d88", "unqualified");
    assert_eq!(run(Cursor::new(unsupported)), Verdict::Unknown);
}
