# Raw30 / C1=1LC / D1=1RE — complete candidate bank

Agent50, 2026-12-01. Exact root `1RB---1RC---0RD1LC1LB1RE------------`. Proposed bound 20000; not yet Lean-accepted.

First query E1 at step 11. Partition by all 24 ordinary E1 assignments; no overlap. With the root split included: 679081 nodes = 47933 open + 128075 last-hole + 462498 cycles + 12280 closed-state + 28295 splits. 43810 NGram + 4060 symmetric run/block candidates. Exact 63 exceptions in [C1OneLCOneRE-discovery.json](C1OneLCOneRE-discovery.json).

- 11 late hole witnesses, max 11102.
- 28 FAR candidates, explicit saturated NFA masks and original-source theorems in [Raw30OneLCOneREFAR.lean](Raw30OneLCOneREFAR.lean).
- 16 aligned-block candidates (14 width 4, one width 2 run summary, one width 3), all alignment zero; cap 20000. See manifest.
- Eight binary-counter proofs in [Raw30OneLCOneREBinary.lean](Raw30OneLCOneREBinary.lean). These replace several large block candidates.

## Binary-counter mathematics

At A, left zipper incl head is `010 ++ U`, right zipper is `000 ++ ds`, where bits of ds are little-endian. All authentic entries have U=1110; ds starts at 1 or 2. A positive epoch advances the ordinary binary increment inc(ds), preserving the frame. Let c be the number of initial ones.

For M37–M41, the 16-step prelude clears four cells and enters E at the first digit. E1 writes 0 and goes right; E0 writes 1 then moves left into F. F0 goes left; F1 returns to A after the sentinel. Recursive carry takes 2c+1 steps, fixed restoration 5, total 22+2c. A1 is parametric, never used in an epoch. For M48/49, prelude enters F with three ones above a zero sentinel. F1 goes right; F0 writes 1 and enters A left; A1 clears to 0 while returning. Same carry cost, three-step restoration, total 20+2c; E0 is parametric. M12 swaps carry/return states F/E and uses an 18-step prelude, giving 24+2c. The proof uses structural induction on ds and the generic never_of_growth original-source bridge.

The exact finite zipper prelude/carry/restoration were tested on 3840 instances for M37/M41/M48; the remaining entries and transition variants were checked by exact finite computation. These are draft Lean proofs until the full preparation gate passes. No claim of global BB(6) decrement. Existing workflow `agent32-raw30-parallel.yml`, input OneLCOneRE, pinned source.
