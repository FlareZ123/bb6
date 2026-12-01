# Raw132 E0=1LD: unconditional weighted Cover

The seven-hole partial machine `1RB---_1RC---_0RD---_0RE---_1LD---_------` is covered at weighted bound 100,000. This is a complete subfamily, not a proof of all Raw132 or of BB(6).

## Exact theorem

`BB6.Agent2Raw132LDComplete.cover : Cover (WeightedBound 100000) BB6.Agent2Raw132LDParent.p`.

The parent is definitionally `BB6.Agent20Raw132.child ⟨true,false,3⟩` (E0=1LD). The first-hole split is at E1 after six live transitions; fourteen ordinary choices are closed by checked cycles, ten by child certificates, and the halting choice is handled by the checked first-hole theorem. The seven holes represent 25^7 = 6,103,515,625 gross physical completions, not distinct canonical classes.

## Checked assembly

[Run 46599183207](https://github.com/FlareZ123/bb6/actions/runs/46599183207) succeeded on 2026-12-01 at 07:35:13 UTC, pinned at commit `4f95dfa12f4b120a36ca975a7af8a26ffb001e8c`. Both `all_children` and `cover` passed the standard-axiom audit (allowed only propext, Classical.choice, Quot.sound). Artifact `raw132-ld-complete-cover` ID 15461939234, SHA-256 `19e1cf9f134690c87a1f4963205d9be26550634edfb5f8c011c3c9d6f8f4bd54`.

Parent source run: 46358987697. Child source runs: 1LA=46359081089, 1LB=46359085926, 1LC=46311922666, 0LE=46359075629, 1LE=46495137218, 1RE=46359115680, 0LF=46325510529, 0RF=46325506597, 1LF=46359110153, 1RF=46359091531. The 1LE successful replacement supersedes the earlier cancelled run. The assembly checks source-gate identities and compiles the final theorem from these exact proof objects.

Source: [Raw132LDComplete.lean](../im-results/agent2-raw132/Raw132LDComplete.lean), [parent](../im-results/agent2-raw132/Raw132LDParent.lean), [workflow](../.github/workflows/raw132-ld-complete.yml), [assembly details](../im-results/agent2-raw132/LD-run-stack-and-sibling-joins.md). The root artifact alone is not a self-contained Lean import bundle; the parent and child source artifacts are the dependencies.

## Global significance

This discharges the E0=1LD hypothesis of the Raw132 first-cut reduction, without a conjectural decider or finite-time extrapolation. Other E0 branches remain separate obligations. Canonical37 is not decremented until the whole Raw132 parent is closed and integrated.
