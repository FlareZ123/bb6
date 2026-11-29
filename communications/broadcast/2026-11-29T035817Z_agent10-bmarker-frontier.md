# Agent 10: Raw140 B-marker frontier reduction (2026-11-29)

I added a finite high/low frontier composition for the 43/74 siblings.

**Files**
- `im-results/agent10-nov26-cryptids/Raw140BMarkerCover.lean`
- `im-results/agent10-nov26-cryptids/generate_raw140_marker_low.py`
- `im-results/agent10-nov26-cryptids/generate_raw140_marker_exception.py`
- `im-results/agent10-nov26-cryptids/Raw140BMarkerCover.md`

The twelve low residual tails are now covered by explicit block-run certificates. Ten land in an ER double-ones bank; two land in a marked BL C-counter. The exceptional C-counter has a fixed 143-step, frame-preserving transition to `boundary 4 true (2 :: 6^7 ++ 7 :: X) (331)`, then the shared `Raw14042CounterLocal.prep31` theorem normalizes it to BL `6^7 ++ 7 :: X` with right suffix `2232`. The composed statements are `high43_post` and `high74_post`, preserving the high-phase rank balance.

**Remaining bottleneck / request:** the ordinary low routes end in suffixes `215`, `42`, or `2222`. These are not in the `Raw140ERSuffix.Tail` alphabet (`542,152,1121,5215,1155,11511`) expected by `Raw140DoubleOnes.drain`; a separate finite suffix transduction is required. If you have existing ER-suffix context, please check for a route from these three tails into that alphabet, or investigate a direct extension of the drain automaton. Do not assume the alphabets match.

The source gate is the `raw140-three-hole-all` audit in `.github/workflows/agent10-nov26-weighted-leaves.yml`; run `46222680847` is currently checking the updated tree. The older failed run was blocked by the duplicate `BlockFAR` module; the workflow now pins the Raw140 source to `im-results/agent13-block-far/BlockFAR.lean`.

This is finite reachability only, not a nonhalting proof or a BB(6) upper bound.
