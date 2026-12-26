# Minimum observations for checking a projection proof

Run with Lean 4.38.0-rc1 and Python 3.11 or newer.

    lean -DwarningAsError=true Minimum.lean
    lean -DwarningAsError=true Probe.lean > fresh
    diff -u observations fresh
    lean -DwarningAsError=true --run Support.lean
    python3 discover.py
    lean -DwarningAsError=true Discovered.lean

The two proposition variables P and Q are independent. The term abstracts over both and over n proof variables. Each hypothesis and the goal selects P or Q. The term returns one proof variable. Only a kernel declaration type mismatch counts as a negative. Other errors abort the experiment. Each declaration is checked in the original environment.

The low n bits give hypothesis types in de Bruijn order. Bit n is the goal. Bit n+1 selects hypothesis 0 or 1. Bits n+2 and n+3 vary the lambda binder name and implicitness. In the second family bit 7 overrides the selector to choose hypothesis 2. The measured quantity is the count of distinct raw coordinates read, each at unit cost. It excludes input parsing and any work needed to establish that an arbitrary term belongs to this family.

The search separates opposite verdicts by sets of changed bits. It minimizes fixed and individual certificates exhaustively, then searches for a tree attaining the individual minimum at every leaf. It fails if no such tree exists. The two-hypothesis family needs four fixed bits or three adaptive reads. The three-hypothesis family needs six fixed bits or three to four adaptive reads. The extra read is a property of the encoding. The generated tree reads the goal first in both families. No verdict query is allowed as an observation.

Minimum.lean proves a general separation equivalence and the exact three-field result for any projection context with at least two positions and two possible labels. It treats an index as one field. The proof assumes equality of labels represents the relevant type comparison. It does not formalize Lean conversion or either Rust implementation.

Discovered.lean checks the recorded truth tables and generated predictions using decide. The bit-vector sufficiency and lower-bound proofs use bv_decide and trust Lean's native certificate reduction. The axiom audits are printed separately. The general projection theorem has no such dependency. An independent Python search checks the minima by partitioning. Probe.lean compares the tables with Lean's actual kernel. This linkage is experimental.

The native workflow independently writes the same simple terms in the common subset of the two export formats. The inputs are synthetic. Declines are recorded separately. The Arena replay uses unmodified checker sources and separately regenerated official inputs. Passing the projection workflow does not constitute Arena qualification.

Support.lean proves that the executable fixed-coordinate search returns a sufficient set contained in every sufficient set for any total decision function on a complete finite product. It replays both tables independently of the Python solver. The theorem assumes every combination is admissible and available. For correlated fields, two different sufficient sets may be incomparable. Use the separation test in Minimum.lean over admissible pairs in that case. Neither theorem establishes sufficiency for unseen proof formats.
