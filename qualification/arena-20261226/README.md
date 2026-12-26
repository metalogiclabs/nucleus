# Independent replay of the renovated Arena

The reference is [Lean Kernel Arena b8e94ca](https://github.com/leanprover/lean-kernel-arena/tree/b8e94ca57517df641e93082d24345ced72e5d009) and [the official test statistics](https://github.com/leanprover/lean-kernel-arena/actions/runs/51921097405/artifacts/17902210042). The independent inputs were regenerated from the Arena recipes. The audit checks all 514 identities, lengths, prescribed outcomes, source revisions, receipt archive digests and unique checker/input pairs.

| Checker | Valid accepted | Invalid rejected | Wrong | Scored declines | Errors or timeouts |
| --- | ---: | ---: | ---: | ---: | ---: |
| Flash | 4 | 2 | 0 | 496 | 0 |
| Nucleus | 146 | 104 | 0 | 252 | 0 |

There are 268 valid, 234 invalid and 12 unscored inputs. Each checker decided three unscored cases and declined nine. A decline establishes no judgment about the proof. The only prescribed cases decided by both were bugs/closure-level-subst and bugs/pi-closure-context. The run establishes no speed ranking or checker consistency result.

[Flash](https://github.com/metalogiclabs/mathgraph-lean-kernel/tree/9c8845cfa78ea2a81be54e6e8754161a38a7fa1c) used two workers, Nat and String extensions and the allow-all axiom policy. The [version guard](https://github.com/metalogiclabs/mathgraph-lean-kernel/blob/9c8845cfa78ea2a81be54e6e8754161a38a7fa1c/src/frontend/parser.rs#L29-L43) excludes 3.2.0. [Nucleus](https://github.com/metalogiclabs/nucleus/tree/ae088a86a40fcd7ad20e9cc2fed8c7c24e8a5da7) used the registered launcher, diagnostics build and frozen flags. Each job built its own locked release binaries. The Flash binaries differed across runners. The evidence applies to the pinned sources and configurations. This is an independent replay outside the leaderboard.

Flash accepted Cedar, ConLeche, Reachability and Navier–Stokes/Euler. On the last input it reported 129,845 checked declarations in 31.295 seconds. This single hosted run is descriptive only. Nucleus correctly rejected eight of 27 bad-prelude inputs and declined the rest.

## Full Mathlib

Both entry points returned 2 on the [matched export](https://github.com/metalogiclabs/nucleus/actions/runs/51930142430). It contains 118,667,316 lines and 6,744,548,877 bytes. Flash stopped at the version guard. Nucleus stopped at the 10 MiB allowance. No end-to-end Mathlib timing is available.

The first direct binary diagnostic lost contact with its runner. The cause is unknown. A [separate bounded diagnostic](https://github.com/metalogiclabs/nucleus/actions/runs/51934010295) used the same Nucleus binary and input. It aborted with an allocation error under an 8,380,160,000-byte address-space limit. Peak RSS was 7,425,688 KiB. This is a process failure. The [3.2 implementation](https://github.com/metalogiclabs/nucleus/blob/ae088a86a40fcd7ad20e9cc2fed8c7c24e8a5da7/src/renovation.rs#L314-L371) discards the full export after 4,096 records while retaining expression objects. The admission paths require the full export. Increasing the launcher's allowance cannot solve this.

## Audit

The [initial run](https://github.com/metalogiclabs/nucleus/actions/runs/51928186008) omitted one performance input via skip-ci and ran Cedar's shell fragment under sh. The [supplement](https://github.com/metalogiclabs/nucleus/actions/runs/51928517678) regenerated that input and used Bash for Cedar. The independent Mathlib launcher replay supersedes the missing launcher receipts. The strict gates remain red on declines.

Run python3 reconcile.py in this directory with GitHub CLI artifact access while the archives remain available. Each ledger row gives the original SHA-256, byte count, outcome and raw return codes. Codes 0, 1 and 2 mean accept, reject and decline respectively. The ledger preserves the outcomes after artifact expiry.
