# 2026-12-01 — Unicode and inductive membership transport boundary

Status: WARRANTED_BOUNDED for the tested transport cases, CANDIDATE for publication. No production source, stacked PR or Arena registration changed.

- Parent: c34ceab8bfa6c233bd272b95a280954aa32fad61 (PR #6).
- Candidate: 3988efc866d4b2e742e470afbbc7f92fdf69176b, .github/experiments/arena-unicode-membership.py, exact Git blob 0e9681db8d0ee1ce55a7d448c9b11e8d721ded15, SHA256 582261a3edc0a828251aea497603e903c6c0b4b3d0b283146bd3790a441dd405. Independently read back and blob matched local source.
- Archived exact baseline ELF SHA256 f6f6bb6ae7dbcf547ea92bd30eaa68ef35de47e66e8831d9ff52f679c6a2017c, from [projection qualification archive 15232137419](https://github.com/metalogiclabs/nucleus/actions/runs/46069181576/artifacts/15232137419). Archive SHA256 c7de913e375eeae30ed36f40ffca884e353b5578d3d5b1c4bb69c4e65ebf8902; 28 CRC entries clean. Original launcher SHA256 98044c312f736b0e23e601ba24a102c1b016428ac51783d5338b7838a08e1580, flags ae08278265b25270208c483a8b10d0c010b39822df382627dc3fdf29a7e1ed4c.
- Exact beta [68988297](https://github.com/leanprover/lean-kernel-arena-beta/commit/68988297b912161ca43906098072d5f06f1659e2), run [46443985974](https://github.com/leanprover/lean-kernel-arena-beta/actions/runs/46443985974). Downloaded tarball artifact 15389818753 SHA256 f850345d438ebcf04d81896629b60776ce03af5085b245b056eda2d6a2b6c402 and site artifact 15389934633 SHA256 28447fc3ad85c3bf6b76842998801e6851057fc8e6703c0885e2291d1bcd6b6b. CRCs clean and 371/371 exported input identities match the site manifest.
- Corrected Unicode generator 6e353b3353f0f8cf45ec21bb7d721b76fd945047; new membership witness [main Arena #419](https://github.com/leanprover/lean-kernel-arena/pull/419), merge cef269dcb1117a1986ac45e08b6d4ddf1efa6d94; upstream checker convergence [#421](https://github.com/leanprover/lean-kernel-arena/pull/421), merge e38a7d3fe9c8bfb9ce98d202a4d4448b1c624b4b.

## Observed outcomes

All eleven original malformed-Unicode exports locally changed ERROR (3) to REJECT (1) with the Unicode-only predecessor. Candidate retains the identical Unicode routine and tests that path before membership; combined launcher refutes all twelve exact beta negatives below before invoking the kernel. The pinned official preview incorrectly accepts eight of the eleven malformed-Unicode inputs.

| Case | Exact input SHA256 | Original | Candidate |
| --- | --- | --- | --- |
| other/name-invalid-byte | 43af67bd9da9eb0f39ae3418efe0866c670911ecbbab7880b3fa13c71014d5fd | ERROR | REJECT |
| other/name-lone-surrogate | 554811aea0fb95e642551b7bfb563a5a440f33f6979b7e6e24d46b69267838c8 | ERROR | REJECT |
| other/name-utf8-surrogate | 286c4a980663a989b30d87f889710cd7d2382b1a75a4e4676054a64b7386ab39 | ERROR | REJECT |
| other/str-cesu8-surrogate-pair | 1931a04478abbd04505ac9323669b4fccd576a420432ddf8bbea2811018946f6 | ERROR | REJECT |
| other/str-invalid-bytes | b2f6d15de4b2a08e7a7a018a2f66bc77149fd5e7a2cf0381f23ffa2e7e0db928 | ERROR | REJECT |
| other/str-lone-low-surrogates | f0553cf6bf1afdc1a541164017ed2617204fd2836ee322de083300232ef87739 | ERROR | REJECT |
| other/str-lone-surrogate | 19ce34a89d71323795ec78a5e8496eb33fb9afa372bbe1188ee259961efa0fb3 | ERROR | REJECT |
| other/str-lone-surrogates | 82669480d8727ab1df98a8248c1214f80f2c524f076aae3b7d7496c4c4104a2d | ERROR | REJECT |
| other/str-overlong | c6bb7b6f23bbe5a28bb48c8de6b3c93b77de208e0b39c5c69a93cabb1a155116 | ERROR | REJECT |
| other/str-reversed-surrogate-pair | 019921982424c799af40ebe55aca62391deed5d47eea79b72a0ee0d55942f4b4 | ERROR | REJECT |
| other/str-utf8-surrogates | 99029768148837ec1d6b000917719d68ccb297c6af0f097e1c793c409c689691 | ERROR | REJECT |
| bugs/orphan-rec | 7bf9afb941f19f5f8e6d64373ae7ac6442cc49e49084c9981a353d6a668b2333 | UNKNOWN | REJECT |
| main/inductive-split-all | 4d6ad32490ec34383db574906d268c9556cfabe196436620118f2cc860546d2e | UNKNOWN | REJECT |

The split-all witness's upstream Git blob 5809543d9212def240adb9748d820d36f00c5085 was recomputed locally. Both membership gains were actual subprocess executions of the original and combined launcher.

14 local lexical controls passed, including valid escaped surrogate pairs, literal backslashes, escaped NUL, Unicode scalar UTF-8 and duplicate-key values. Full 371-input transport qualification: 12 prescribed negatives intercepted; 359 exact command/input/environment delegations identical under a mocked subprocess. Receipt SHA256 9d88315037a9cbae1d17855ba94fd6a516ee6b7682d73163d458a1b3987ce523. This is a transport proof-boundary test, not 371 independent kernel replays. Initial full live replay exceeded the local tool budget after 35 collected rows; no full semantic qualification claimed. The 22 targeted live replays completed, 11 ERROR→REJECT and 11 UNKNOWN preserved; targeted rows SHA256 55e932099e3d8f52a253189d39f923d449baf4911eee2ba9ef8de0b5c2d0ab61.

Six source-derived safe-inductive controls from authentic tutorial/044_natDef (original ACCEPT): unsafe constructor, forged unsafe constructor, missing constructor, unsafe recursor, forged unsafe recursor, omitted recursor all UNKNOWN in the combined launcher. No unsafe acceptance, but official #16894 exact-version replay not performed; valid recursor omission support remains UNKNOWN. Four positive and three negative renovation unit-like cases remain UNKNOWN; the site oracle is a8ad4db, predating merged unit-like expansion c2da3c863315fd923d232841016187667476ff7e, so do not interpret the old official rejection of four positives as their intended new semantics. Three valid string escape proofs and one NUL inequality also remain UNKNOWN.

Earlier independent projection candidate (not composed here): run 46069181576 SUCCESS, archive 15232137419, source tree 4ed17b5e3851929b4b57351ae231fd234afc10b3. Preview/current cohorts 104/51/201 → 110/51/195; prior 65/51/240 → 66/51/239. Three overlapping cohorts total 1068 comparisons, no violations, six distinct positive gains in current/preview; do not add overlaps. Keep candidate lineages separate until exact composition qualification.

Next: qualify narrow boundary candidate in full native/legacy CI and compose with qualified projection source only after independent gates. Test actual expanded eta with a pinned post-c2da3c86 official oracle and explicit checked unit-like certificates; never infer unit-like authority merely from a feature flag or a type name. Retain UNKNOWN for unproved proofs.
