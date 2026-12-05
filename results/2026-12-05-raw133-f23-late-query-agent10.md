# Raw133 F23: exact 58,994,227-transition halter and one-hole weighted maximum

**Established, original-source Lean check passed.** The exact one-hole table is

    1RB0LF1RC0RE0RD1RB1LE---0LA0RF0RD1RF

in row order A0,A1,...,F0,F1. The unique missing transition is D1. For every compatible completion the first 58,994,226 transitions are ordinary, and the next query is D1. The halt completion therefore takes exactly 58,994,227 transitions including the halt instruction; all 24 ordinary completions have no halt row and run forever. The **exact weighted maximum** is 58,994,228, accounting for the possible normalized blank delay of one step.

## Exact accelerated calculation

Use the repository's left stack convention (head cell first, included in the left stack) and right stack (nearest cell first), with zero padding. Write C(l,n) for state A with left stack 0 1^l and right stack 010 1^n. After 14 ordinary transitions from blank, the machine reaches C(0,2). All the following counts are ordinary transitions, before the halt instruction:

| Input | Output | Cost |
|---|---|---:|
| C(l,n), n >= 4 | C(l+5,n-3) | 6n-9 |
| C(l,1) | C(0,l+6) | 5l+38 |
| C(l,2) | C(0,l+7) | 5l+46 |
| C(l,3) | A, left 0, right 010 1^(l+5) 0 1^4 | 5l+60 |
| Escaped configuration above | D1 query | l+10 |

The first line iterates exactly q times from C(l,3q+s+1), giving C(l+5q,s+1) in 9q²+6q(s+1) transitions. Consequently, the first two residues give outer return rules C(0,3q+1) -> C(0,5q+6) at cost 9q²+31q+38, and C(0,3q+2) -> C(0,5q+7) at cost 9q²+37q+46. The third residue is an escape, not another unary sweep.

The blank-root outer lengths are 2,7,16,31,56,97,166,281,472,791,1322,2207,3682,6141. The last length is 3*2046+3, so after the final 2046 sweeps the configuration is C(10230,3). The cumulative time at that point is 58,932,776. The two terminal rules cost 6*10230+70=61,450, giving 58,994,226. The final D1 configuration has left stack 10 1^10232 00 1^5 and right stack 1^3.

## Formal source

[Source](../im-results/agent30-raw133-0la-neighbor/F23LateQuery.lean), commit [0a7dc529](https://github.com/FlareZ123/bb6/commit/0a7dc52903c0e50b6fdad355fea78e5f33c9a4c4). The primitive left/right scan lemmas are inductive over arbitrary block lengths; the short bridges are definitional computations on the exact literal table. Reachability is composed modulo blank padding and transported through the repository's original-machine zipper semantics, not an untrusted simulator. The halt count is also independently reproduced by a direct primitive simulation.

Lean 4.36.0-rc2 accepted the file locally and in [source-closure run 47557439011](https://github.com/FlareZ123/bb6/actions/runs/47557439011). Exported [compiled closure](https://github.com/FlareZ123/bb6/actions/runs/47557439011/artifacts/15948761333) and [audit](https://github.com/FlareZ123/bb6/actions/runs/47557439011/artifacts/15948393012). The theorem **BB6.Agent10F23LateQuery.exact_weighted_max** states, for every natural B,

    Cover (WeightedBound B) parent <-> 58994228 <= B.

Its reported transitive axioms are propext, Classical.choice and Quot.sound. The first_query, root_query and halt_exact theorems use only propext and Quot.sound.

## Integration and limits

This is the formerly unresolved residual 10 from F23 (F1=1RF), move 09 of its F0 receiving cut. The other 29 residuals have candidate FAR certificates in the pinned discovery roster, not established by this theorem. The exact F23 receiving source is prepared in [Agent10Raw133F23.lean](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133F23.lean) and [grouped_f23_ci.py](../im-results/agent30-raw133-0la-neighbor/grouped_f23_ci.py). A checked unconditional F23 parent would cover 25^5 labelled completions at bound 60,000,000; it must then be consumed by the six-hole Raw133 cut. Neither that integration nor a decrease in the global Canonical37 residual count follows from this leaf result alone.
