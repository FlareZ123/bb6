# Raw133 E0=0LA — H272-containing nested Covers

## Complete six-hole Cover (2026-12-07)

**Accepted:** `BB6.Agent30Raw133Join6Closed.six_hole_cover` proves `Cover (WeightedBound (2^280)) Agent10Raw133Join6V11.parent` without residual hypotheses, covering all 25^6 labelled completions. [Result](../../results/2026-12-07-raw133-six-hole-pushdown-cover-agent30.md), [run 47855650339](https://github.com/FlareZ123/bb6/actions/runs/47855650339), artifact 16077316500 SHA256 `d5da86284e682e3c9930e711ceeb8991c952ffb14e8e6bd95e2d6996d1b95f70`. Use the compiled closure for the next Raw133 parent; no need to replay prior banks. r0/r5 both proved by [PDS saturation](F17Pushdown.md) and original-source Lean run 47853420796.

## Historical accepted two-residual conditional Cover

The strongest integrated result is [Agent10Raw133Join6V20Two.lean](Agent10Raw133Join6V20Two.lean):
`BB6.Agent10Raw133Join6V20Two.six_hole_cover_of_remaining` reduces the weighted bound `2^280` for `Agent10Raw133Join6V11.parent` to the two exact one-hole Covers at intermediate bound 1,000,000 below. The independent source gate [47849930409](https://github.com/FlareZ123/bb6/actions/runs/47849930409) passed, including the axiom audit, receiving identities, and artifact upload. Artifact `raw133-six-hole-two-residuals`, ID 16075292045, SHA256 `7eb5863f01a36ac0c538f58f729a8e095375329f36ccc27796eaba405ee61b38`. Source commit `6fa8eed78998eba841b063ea0fa93bf6e6e7ae65`.

The two coarse five-hole residuals had labelled mass 19,531,250. The accepted new frontier has labelled mass 50 (proved `remaining_count=2`, `remaining_holes=1`, `cylinder_mass_sum=50`), a factor 390,625 reduction. These are counts of labelled completions in this local cut, not distinct global machines or a decrement in global hypotheses.

| Exact table (--- is the B1 hole) | Remaining work |
|---|---|
| `1RB0LF1RC---0RD1RE1LE0RC0LA0RA0LA1LF` (r0) | [F17R0Macro.lean](F17R0Macro.lean): exact arbitrary alternating-pair and unary A-return rules |
| `1RB0LF1RC---0RD1LD1LE0RE0LA0RA1LE1LF` (r5) | [F17R5Macro.lean](F17R5Macro.lean): exact six right rules and two arbitrary unary left rules |

The two macro reductions are locally Lean-checked; they prove that every A configuration except the forbidden local event (A reading 0 with 1 immediately to its right) returns to A after a positive finite defined run. For each machine the outstanding sufficient condition is avoidance of that event along its blank-start orbit. The macro reductions alone did not supply the residual Covers; the new independent PDS certificates do.

## Constituent source-accepted results

* F15: [Agent10Raw133F15Closed.lean](Agent10Raw133F15Closed.lean), full five-hole Cover accepted [47847233038](https://github.com/FlareZ123/bb6/actions/runs/47847233038), artifact 16073350335, SHA256 `a376d6ac89bde8b24330e7e08f45ee4aeff249eba09fb2dd76f59f024fecabd0`. The three long prefix checks formerly blocked by resource limits were compressed using [CompressedTrace.lean](CompressedTrace.lean) and [f15_compress_prefix.py](f15_compress_prefix.py), checking symbolic repeated sweeps in arbitrary zipper contexts. The 83,342-step trace has 1,971 raw steps and 81,371 swept steps.
* F17: [Agent10Raw133F17Two.lean](Agent10Raw133F17Two.lean) checks both directions of exact residual-roster equality, covering six of eight prior residuals. Four new arbitrary-length invariants: [radix-4](F17Radix4.lean), [E1L](F17Radix4E1L.lean), [E1R](F17Radix4E1R.lean), [E1B](F17Radix4E1B.lean). Two inherited exact proofs: [F17FourDigit.lean](F17FourDigit.lean). All consumed by run 47849930409. Earlier F17ThreeGrowth proves different D1=0LA tables and is not used for the D1=0RA targets.
* Earlier accepted unconditional three- and four-hole Covers: `BB6.Agent30Raw133Join.three_hole_cover` ([46982043447](https://github.com/FlareZ123/bb6/actions/runs/46982043447)), `BB6.Agent30Raw133Join4.four_hole_cover` ([47052190547](https://github.com/FlareZ123/bb6/actions/runs/47052190547)); [H272 source rank cut](../../results/2026-12-02-h272-two-sided-rank-cut-agent30.md) underlies these.

## Reproduction and next work

Run the manual `raw133-six-hole-two.yml` workflow, which joins the previously accepted closure artifacts through `v20two_ci.py` and checks exact table identities. F15 can be reproduced with the manual `raw133-f15-compressed.yml` workflow. No automatic per-commit workflow is needed. The earlier finite tree/FAR and modular sibling exploration, including exact candidate manifests and reproduction commands, remains available in the [historical README revision](https://github.com/FlareZ123/bb6/blob/f04cf67e0181ab021316fa0a3cb9543f10eb52ed/im-results/agent30-raw133-0la-neighbor/README.md) and repository files.

Next: consume the complete six-hole Cover into the exact Raw133 parent receiver. Do not mark the entire Raw133 parent or BB(6) solved.
