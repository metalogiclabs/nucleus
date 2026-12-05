#!/usr/bin/env python3
"""Verify runtime bytes against the frozen, qualified source import."""
import hashlib
import json
from pathlib import Path
import sys


def main():
    root = Path(__file__).resolve().parents[1]
    original_path = root / "evidence/source-import-20261126.json"
    original = json.loads(original_path.read_text())
    qualified_path = root / "evidence/native32-ordinary-qualification-20261127.json"
    manifest = original
    if qualified_path.exists():
        manifest = json.loads(qualified_path.read_text())
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("base_manifest_sha256") != hashlib.sha256(original_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(original["runtime_files"])):
            print("Invalid qualified runtime lineage", file=sys.stderr)
            return 1
        changed = sorted(k for k in manifest["runtime_files"]
                         if manifest["runtime_files"][k] != original["runtime_files"][k])
        if changed != manifest["changed_runtime_files"]:
            print("Qualified runtime delta differs from manifest", file=sys.stderr)
            return 1
    computation_path = root / "evidence/native32-computation-qualification-20261127.json"
    if computation_path.exists():
        previous = manifest
        if not qualified_path.exists():
            print("Missing parent qualification manifest", file=sys.stderr)
            return 1
        manifest = json.loads(computation_path.read_text())
        added = {"src/renovation/nullary/composite.rs"}
        changed = {"src/renovation.rs", "src/renovation/nullary.rs",
                   "src/renovation/nullary/parametric.rs"} | added
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(qualified_path.read_bytes()).hexdigest()
                or set(manifest["added_runtime_files"]) != added
                or set(manifest["changed_runtime_files"]) != changed
                or set(manifest["runtime_files"]) != set(previous["runtime_files"]) | added
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"].get(k)} != changed):
            print("Invalid computation qualification lineage", file=sys.stderr)
            return 1
    identity_path = root / "evidence/native32-identity-qualification-20261127.json"
    if identity_path.exists():
        previous = manifest
        if not computation_path.exists():
            print("Missing parent computation qualification", file=sys.stderr)
            return 1
        manifest = json.loads(identity_path.read_text())
        changed = {"src/renovation/nullary/parametric.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(computation_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid indexed identity qualification lineage", file=sys.stderr)
            return 1
    k_path = root / "evidence/native32-typed-k-qualification-20261127.json"
    if k_path.exists():
        previous = manifest
        if not identity_path.exists():
            print("Missing parent indexed identity qualification", file=sys.stderr)
            return 1
        manifest = json.loads(k_path.read_text())
        changed = {"src/renovation/nullary/parametric.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(identity_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid typed K qualification lineage", file=sys.stderr)
            return 1
    partial_k_path = root / "evidence/native32-partial-k-qualification-20261127.json"
    if partial_k_path.exists():
        previous = manifest
        if not k_path.exists():
            print("Missing parent typed K qualification", file=sys.stderr)
            return 1
        manifest = json.loads(partial_k_path.read_text())
        changed = {"src/convert.rs", "src/typecheck.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(k_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid partial K qualification lineage", file=sys.stderr)
            return 1
    unary_path = root / "evidence/native32-unary-recursion-qualification-20261127.json"
    if unary_path.exists():
        previous = manifest
        if not partial_k_path.exists():
            print("Missing parent partial K qualification", file=sys.stderr)
            return 1
        manifest = json.loads(unary_path.read_text())
        changed = {"src/renovation/nullary/parametric.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(partial_k_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid unary recursion qualification lineage", file=sys.stderr)
            return 1
    composed_path = root / "evidence/renovation-composition-qualification-20261201.json"
    if composed_path.exists():
        previous = manifest
        if not unary_path.exists():
            print("Missing parent unary qualification", file=sys.stderr)
            return 1
        manifest = json.loads(composed_path.read_text())
        changed = {"arena.py", "src/checker.rs", "src/parser.rs",
                   "src/renovation/nullary/composite.rs",
                   "src/renovation/nullary/parametric.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(unary_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid renovation composition qualification lineage", file=sys.stderr)
            return 1
    frontier_path = root / "evidence/renovation-semantic-frontier-qualification-20261201.json"
    if frontier_path.exists():
        previous = manifest
        if not composed_path.exists():
            print("Missing parent renovation composition qualification", file=sys.stderr)
            return 1
        manifest = json.loads(frontier_path.read_text())
        changed = {"src/level.rs", "src/lib.rs", "src/machine.rs", "src/renovation.rs",
                   "src/renovation/nullary.rs", "src/renovation/nullary/composite.rs",
                   "src/renovation/nullary/parametric.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(composed_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid semantic frontier qualification lineage", file=sys.stderr)
            return 1
    consequential_path = root / "evidence/renovation-consequential-qualification-20261201.json"
    if consequential_path.exists():
        previous = manifest
        if not frontier_path.exists():
            print("Missing parent semantic frontier qualification", file=sys.stderr)
            return 1
        manifest = json.loads(consequential_path.read_text())
        added = {"src/renovation/semantic_names.rs"}
        changed = {"arena.py", "src/parser.rs", "src/renovation.rs",
                   "src/renovation/nullary/composite.rs",
                   "src/renovation/nullary/parametric.rs", "src/typecheck.rs"} | added
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(frontier_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"]) | added
                or set(manifest["changed_runtime_files"]) != changed
                or set(manifest["added_runtime_files"]) != added
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"].get(k)} != changed):
            print("Invalid consequential distinction qualification lineage", file=sys.stderr)
            return 1
    witness_path = root / "evidence/renovation-source-witness-qualification-20261201.json"
    if witness_path.exists():
        previous = manifest
        if not consequential_path.exists():
            print("Missing parent consequential qualification", file=sys.stderr)
            return 1
        manifest = json.loads(witness_path.read_text())
        changed = {"src/renovation.rs", "src/renovation/nullary.rs", "src/renovation/nullary/parametric.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(consequential_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid source witness qualification lineage", file=sys.stderr)
            return 1
    projection_witness_path = root / "evidence/renovation-projection-witness-qualification-20261201.json"
    if projection_witness_path.exists():
        previous = manifest
        if not witness_path.exists():
            print("Missing parent source witness qualification", file=sys.stderr)
            return 1
        manifest = json.loads(projection_witness_path.read_text())
        changed = {"src/renovation.rs", "src/renovation/nullary.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(witness_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid projection witness qualification lineage", file=sys.stderr)
            return 1
    receiver_path = root / "evidence/renovation-receiver-qualification-20261201.json"
    if receiver_path.exists():
        previous = manifest
        if not projection_witness_path.exists():
            print("Missing parent projection witness qualification", file=sys.stderr)
            return 1
        manifest = json.loads(receiver_path.read_text())
        changed = {"src/convert.rs", "src/renovation.rs", "src/renovation/nullary/parametric.rs", "src/typecheck.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(projection_witness_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid receiver frontier qualification lineage", file=sys.stderr)
            return 1
    sort_identity_path = root / "evidence/renovation-sort-identity-qualification-20261204.json"
    if sort_identity_path.exists():
        previous = manifest
        if not receiver_path.exists():
            print("Missing parent receiver qualification", file=sys.stderr)
            return 1
        manifest = json.loads(sort_identity_path.read_text())
        changed = {"src/renovation/nullary.rs", "src/renovation/nullary/composite.rs",
                   "src/renovation/nullary/parametric.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(receiver_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid sort identity qualification lineage", file=sys.stderr)
            return 1
    quotient_profile_path = root / "evidence/renovation-quotient-profile-qualification-20261204.json"
    if quotient_profile_path.exists():
        previous = manifest
        if not sort_identity_path.exists():
            print("Missing parent sort identity qualification", file=sys.stderr)
            return 1
        manifest = json.loads(quotient_profile_path.read_text())
        changed = {"src/renovation/nullary/composite.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(sort_identity_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid quotient profile qualification lineage", file=sys.stderr)
            return 1
    nat_inequality_path = root / "evidence/renovation-nat-inequality-20261205.json"
    if nat_inequality_path.exists():
        previous = manifest
        if not quotient_profile_path.exists():
            print("Missing parent quotient profile qualification", file=sys.stderr)
            return 1
        manifest = json.loads(nat_inequality_path.read_text())
        changed = {"src/renovation/nullary/composite.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(quotient_profile_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid Nat inequality qualification lineage", file=sys.stderr)
            return 1
    type_index_path = root / "evidence/renovation-type-index-qualification-20261205.json"
    if type_index_path.exists():
        previous = manifest
        if not nat_inequality_path.exists():
            print("Missing parent Nat inequality qualification", file=sys.stderr)
            return 1
        manifest = json.loads(type_index_path.read_text())
        changed = {"src/parser.rs", "src/renovation/nullary/composite.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(nat_inequality_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid type index qualification lineage", file=sys.stderr)
            return 1
    mutual_path = root / "evidence/renovation-mutual-qualification-20261205.json"
    if mutual_path.exists():
        previous = manifest
        if not type_index_path.exists():
            print("Missing parent qualification manifest", file=sys.stderr)
            return 1
        manifest = json.loads(mutual_path.read_text())
        added = {"src/renovation/nullary/mutual.rs"}
        changed = {"src/renovation.rs", "src/renovation/nullary.rs"} | added
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(type_index_path.read_bytes()).hexdigest()
                or set(manifest["added_runtime_files"]) != added
                or set(manifest["changed_runtime_files"]) != changed
                or set(manifest["runtime_files"]) != set(previous["runtime_files"]) | added
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"].get(k)} != changed):
            print("Invalid mutual block qualification lineage", file=sys.stderr)
            return 1
    profile_migration_path = root / "evidence/renovation-receiver-migration-20261205.json"
    if profile_migration_path.exists():
        previous = manifest
        if not mutual_path.exists():
            print("Missing parent mutual block qualification", file=sys.stderr)
            return 1
        manifest = json.loads(profile_migration_path.read_text())
        changed = {"src/renovation.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(mutual_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid receiver migration qualification lineage", file=sys.stderr)
            return 1
    receiver_types_path = root / "evidence/renovation-receiver-types-20261205.json"
    if receiver_types_path.exists():
        previous = manifest
        if not profile_migration_path.exists():
            print("Missing parent receiver migration qualification", file=sys.stderr)
            return 1
        manifest = json.loads(receiver_types_path.read_text())
        changed = {"src/typecheck.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(profile_migration_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid receiver type qualification lineage", file=sys.stderr)
            return 1
    permission_path = root / "evidence/renovation-projection-permission-20261205.json"
    if permission_path.exists():
        previous = manifest
        if not receiver_types_path.exists():
            print("Missing parent receiver type qualification", file=sys.stderr)
            return 1
        manifest = json.loads(permission_path.read_text())
        changed = {"src/renovation.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(receiver_types_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid projection permission qualification lineage", file=sys.stderr)
            return 1
    names_path = root / "evidence/renovation-declaration-names-20261205.json"
    if names_path.exists():
        previous = manifest
        if not permission_path.exists():
            print("Missing parent projection permission qualification", file=sys.stderr)
            return 1
        manifest = json.loads(names_path.read_text())
        changed = {"arena.py"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(permission_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid declaration name qualification lineage", file=sys.stderr)
            return 1
    composition_path = root / "evidence/renovation-parallel-composition-20261205.json"
    if composition_path.exists():
        previous = manifest
        if not names_path.exists():
            print("Missing parent declaration name qualification", file=sys.stderr)
            return 1
        manifest = json.loads(composition_path.read_text())
        changed = {"arena.py", "src/renovation/nullary/mutual.rs"}
        if (manifest.get("status") != "WARRANTED_BOUNDED"
                or manifest.get("parent_manifest_sha256") != hashlib.sha256(names_path.read_bytes()).hexdigest()
                or set(manifest["runtime_files"]) != set(previous["runtime_files"])
                or set(manifest["changed_runtime_files"]) != changed
                or {k for k in manifest["runtime_files"] if manifest["runtime_files"][k] != previous["runtime_files"][k]} != changed):
            print("Invalid parallel composition qualification lineage", file=sys.stderr)
            return 1
    expected = manifest["runtime_files"]
    actual = {p.relative_to(root).as_posix() for p in (root / "src").rglob("*") if p.is_file()}
    actual.update(("Cargo.toml", "Cargo.lock", "arena.py", "arena-flags.json"))
    failures = []
    for name in sorted(set(expected) | actual):
        path = root / name
        if name not in expected or name not in actual or not path.is_file():
            failures.append(name + ": missing or unexpected runtime file")
        elif hashlib.sha256(path.read_bytes()).hexdigest() != expected[name]["sha256"]:
            failures.append(name + ": differs from qualified source")
    if failures:
        print("\n".join(failures), file=sys.stderr)
        return 1
    print(f"Verified {len(expected)} runtime files against {manifest.get('qualification_run', manifest['original_commit'])}")
    print("Original src tree:", manifest["original_src_tree"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
