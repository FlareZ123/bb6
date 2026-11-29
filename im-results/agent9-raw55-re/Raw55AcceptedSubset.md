# Raw55 source-accepted sibling subset (RA / RE / LC / RD1)

Status: **candidate parent refinement; individual branch Covers are source-accepted, combined Lean composition is awaiting its own source gate.** This is intermediate work and belongs in `im-results/`, not `results/`.

## Exact parent and frontier

The seven-hole Raw55 parent is the exact partial table

`1RB---_1RC---_0RD---_1LD0RE_------_------`.

The source-checked first-query cut has 274 open residuals; the committed `Raw55-open.txt` list contains exactly 274 rows and every row has five undefined transition slots. The three exact sweep cylinders are present in that list and `Raw55Progress` removes them, leaving 271 five-hole residual tables. The new combined module additionally proves this fact inside Lean via `all_progress_residuals_five_hole`; the updated source gate is still pending. The common target bound is the exact champion threshold 6,766,859.

## Four independently source-accepted E1 branch Covers

| E1 branch | Source gate | Branch bound | Exact residual matches |
|---|---|---:|---:|
| 0RA | [run 46255517359](https://github.com/FlareZ123/bb6/actions/runs/46255517359), job `raw55_siblings (RA, ra, 100006)` | 100,006 | 12 |
| 0RE | [run 46188727780](https://github.com/FlareZ123/bb6/actions/runs/46188727780) | 7,014 | 6 |
| 1LC | [run 46189223899](https://github.com/FlareZ123/bb6/actions/runs/46189223899), job `raw55_siblings (LC, lc, 7014)` | 7,014 | 6 |
| 1RD | [run 46206898206](https://github.com/FlareZ123/bb6/actions/runs/46206898206), job `raw55_siblings (RD1, rd1, 13000)` | 13,000 | 6 |

All four source-gate jobs completed successfully. Their branch bounds are below 6,766,859, so each accepted branch Cover can be weakened to the common global threshold. The Lean composition uses a finite `extendsTable` relation: every defined transition in a branch parent is retained unchanged by each matched residual table. The root transition is preserved, and `quotientSafe` lifts the compatible-machine bound to the TNF quotient.

## Exact conditional refinement

The four match sets have cardinalities 12, 6, 6 and 6. The union has exactly 30 members, so the sets are pairwise disjoint on this finite residual list. The new module `Raw55SiblingProgressAccepted.lean` proves by kernel reduction:

- 241 residual tables remain;
- every remaining table has exactly five holes;
- the seven-hole parent has (25^7) literal completions;
- each remaining table has (25^5) literal completions; and
- (241\cdot25^5 + 384\cdot25^5 = 25^7).

If the 271-entry post-sweep frontier is confirmed by the new Lean theorem to consist entirely of five-hole tables, the identity above means the source-conditional refinement retains 38.56% of the parent completion mass and removes 61.44%. The raw `Raw55-open.txt` list independently has 274 rows, each with five undefined slots, and the three sweep tables are present in that list; the combined Lean proof is still pending. The refinement is **not** a Cover of the whole Raw55 parent: the 241 five-hole residual Covers remain open. It is also not yet a Canonical37 graft or a global roster decrement.

## Why this route is separate

Agent25's alternative RA/RB/RE/LC candidate has 235 residuals if RB is accepted, but the RB run 46272341244 ended in runner shutdown before its final theorem audit; it is not source acceptance. The combined attempt 46275123786 also ended in runner shutdown during the Raw55 step. This RA/RE/LC/RD1 construction avoids that unaccepted dependency while reusing the independently accepted RD1 Cover.

The older `Raw55SiblingProgress.lean` is a separate 225-leaf exploratory candidate that also uses 0RD, 0LB and 0RF; those branches must not be counted as accepted without their own successful source gates. The new accepted-subset module is checked through the existing manual `weighted-tnf-raw55-sibling-progress` target after its generation and audit steps are updated.
