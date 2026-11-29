# Exact stuttering equivalences for two Raw56 1RF hard pairs

Two pairs of outstanding single-hole cylinders admit a common accelerated transition semantics. In the frozen Raw56 E1=0LE inventory, these are:

| Family | false variant | true variant |
|---|---|---|
| one | 23904: `1RB0RD_1RC---_0RD0RA_1LD1LE_1RF0LE_0LF1RC` | 24607: `1RB0RD_1RC---_0RD0RA_1LD1LE_1RF0LE_0RD1RC` |
| two | 23939: `1RB0RC_1RC---_0RD0LE_1LD1LE_1RF0LE_0RA0LC` | 23940: `1RB0RC_1RC---_0RD0LE_1LD1LE_1RF0LE_0RA0LE` |

All four have only B1 unspecified. For a partial table p let U(p) mean every compatible full table never halts from blank.

**Theorem:** U(23904) iff U(24607), and U(23939) iff U(23940).

Proof: in the projected zipper semantics, retain all states except F as synchronization boundaries. Away from E0, both variants in each family take an identical one-step transition or both fail at B1. For E0, group the following F excursion into one block. For family one, F0 in the false variant goes left, reads the 1 just written by E0, then returns right to C0 and takes the same 0RD move as the true variant. Its block takes four raw steps versus two. For F1 both take two. For family two, F1 writes 0 and moves left into C or E; the newly scanned 1 is guaranteed by E0, and both C1 and E1 are 0LE. Both blocks take three steps. F0 takes two in both. The resulting projected configurations are identical in each case, including arbitrary tails and empty lists. Every successful block ends outside F and has strictly positive cost.

Induction pairs arbitrarily long live prefixes of either variant with arbitrarily long live prefixes of its counterpart. Prefix closure proves equality of the all-prefix liveness predicates. For any partial table, this predicate is equivalent to U: one direction is zipper soundness for every compatible completion; the other uses the halt-filled completion, for which projected partial execution agrees exactly with raw execution. Thus the equivalences apply directly to universal nonhalting certificates, rather than requiring a specially formulated invariant proof for the donor.

Formal sources:
- [Raw56LEStutter.lean](../im-results/agent1-raw56/le/Raw56LEStutter.lean), commit 01da8690ed980a91054c98ac448b6d5ac098e66a, blob 5fc804d13da01fe64df5ef0c6fdde50e0661530d.
- [Raw56LEStutterCover.lean](../im-results/agent1-raw56/le/Raw56LEStutterCover.lean), commit 7cea98cd5ad7830b1919a7563b3a617329a6ce58, blob 153ad64cdd37a2e794fc74fc5d1cc0917d0c4c20.

**Original-source Lean acceptance:** [CI run 46222536502](https://github.com/FlareZ123/bb6/actions/runs/46222536502), [artifact 15294113224](https://github.com/FlareZ123/bb6/actions/runs/46222536502/artifacts/15294113224), SHA-256 `94ac68870a29a7c5cc4ffeb5ca43ac88f073920ff5a7f3d752f23db681331623`. The workflow compiled both modules against the exact accepted Raw56 E0=0RA source closure from run 46203664861, required `BB6.Agent4Raw56.LEStutter.universal_iff`, and passed the repository's standard-axiom gate with only `propext` and `Quot.sound`. It also rejected `sorryAx` and `native_decide`. No numerical trace is used in the proof.

This reduces two pairs to two independent nonhalting obligations. It does **not** yet establish U for either pair. In particular, machine 23042 has a related empirical E-boundary trace but is not covered by this proof; its B0-to-C path needs a separate invariant. The finite-prefix time difference also means that no halting-time bound can be transferred unchanged.
