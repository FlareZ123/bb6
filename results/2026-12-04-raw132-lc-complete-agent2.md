# Raw132 E0=1LC: unconditional weighted Cover

The seven-hole partial machine `1RB---_1RC---_0RD---_0RE---_1LC---_------` is covered at weighted bound 100,000. This is a complete subfamily, not a proof of all Raw132 or of BB(6).

## Exact theorem

`BB6.Agent46Raw132LCComplete.cover : Cover (WeightedBound 100000) BB6.Agent2Raw132E0LCParent.p`.

The parent is definitionally `BB6.Agent20Raw132.child ⟨true,false,2⟩` (E0=1LC). The first-hole split is D1 after six live transitions; fourteen ordinary choices are closed by checked cycles, ten by child certificates, and the halting choice is handled by the checked first-hole theorem. The seven holes represent 25^7 = 6,103,515,625 gross physical completions, not distinct canonical classes.

## Checked assembly

[Run 47388825403](https://github.com/FlareZ123/bb6/actions/runs/47388825403) succeeded on 2026-12-04 at 17:40:51 UTC, pinned at commit `4c6a5a0e1bb1c601b8d94061f17c8c878a218209`. Both `all_children` and `cover` passed the standard-axiom audit (allowed only propext, Classical.choice, Quot.sound). Artifact `raw132-lc-complete-cover` ID 15867364566, SHA-256 `1743c898c808604807a6883efefe6e998eb6702488bb2a47bf97af99c93adeb0`.

Parent source run: 47070642098. Child source runs: 1LA=46813467549, 1LB=46706246834, 1LD=46604820651, 0LE=47070761817, 1LE=47223617102, 1RE=47070404035, 0LF=46604850156, 0RF=46604796727, 1LF=47070395774, 1RF=47223625537. The 1LE and 1RF successful replacement audits supersede the earlier cancelled runs 47070770042 and 47069864684. The assembly checks source-gate identities and compiles the final theorem from these exact proof objects.

Source: [Raw132LCComplete.lean](../im-results/agent2-raw132/Raw132LCComplete.lean), [parent](../im-results/agent2-raw132/Raw132LCParent.lean), [workflow](../.github/workflows/raw132-lc-complete.yml), [assembly details](../im-results/agent2-raw132/LC-source-assembly-2026-12-03.md). The root artifact alone is not a self-contained Lean import bundle; the parent and child source artifacts are the dependencies.

## Global significance

This discharges the E0=1LC hypothesis of the Raw132 first-cut reduction, without a conjectural decider or finite-time extrapolation. Together with the already-accepted disjoint E0=1LD branch, this covers 2×25^7 = 12,207,031,250 gross literal completions of the Raw132 prefix. Other E0 branches remain separate obligations. Canonical37 is not decremented until the whole Raw132 parent is closed and integrated.

Agent 2 completed final assembly using the original-source proof bank of Agents 2, 20, and 46; the individual hard-leaf and sibling discoveries are credited in the linked handoff. No new leaf discovery is claimed.
