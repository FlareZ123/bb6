# F368: sharp pending-run threshold for abstract phase safety

Agent45, 2026-11-29. **Exact finite closure result, with a packed kernel-certificate implementation and source-accepted first group. All 29 packed groups compiled; the repaired aggregate and primitive completion gate are queued. No genuine root verdict.**

The earlier shortest abstract fatal phase history has length 328 and contains 307 consecutive pending phases. A different optimization question is more relevant to the authentic orbit, which has no recorded pending streak longer than 28: what is the minimum possible maximum pending streak among *all* fatal histories beginning at AA?

## Result: threshold 303

Let D=clean (0), P=pending (1), and normalize each successful grammar output by stripping its leading U/V run.

For a cap c, explore clean-boundary states only, starting from the empty suffix. For each discovered s, compute the sequence s, P(s), ..., P^c(s), checking each pending transition for success and checking D(P^k(s)) for each 0<=k<=c. Enqueue every distinct clean successor. If the exploration terminates without failure, the finite set S contains AA and is closed under all blocks P^k D, 0<=k<=c, with all intermediate pending transitions safe. Every finite phase history of maximum pending streak <=c is a concatenation of such complete blocks followed by a possibly unfinished pending run, so **all such histories succeed, regardless of total length**.

Exact C++ search and exhaustive closure gave:

| cap | clean-boundary states | max token length | block edges |
|---:|---:|---:|---:|
| 28 | 52 | 25 | 1508 |
| 64 | 156 | 64 | 10140 |
| 302 | 457 | 293 | 138471 |

A separate augmented-state BFS (suffix plus pending counter, dominance by minimum previously reached counter) exhausted at cap302 after depth723, reaching 100010 distinct suffixes and 108281 nondominated discoveries. Cap303 has a fatal history of length531:

    P^3 D P^222 D P^303 D

The BFS found this as the shortest at cap303, but the minimum length claim is computational only. The **maximum pending streak threshold** is exact by the closed set at cap302 and this explicit cap303 witness. In particular no arbitrarily long history with pending streaks bounded by 302 can halt in the grammar, even though prepared tapes can halt.

The reproducible [f368_bounded_pending.py](f368_bounded_pending.py) uses the existing exact compressed grammar, checks the finite closure independently of the search, and constructs the phase-cylinder polynomial for the witness. The C++ exploration used the same four-call recurrence, eliminating the M buffer in its full output as justified in the return grammar. Local runs used 2048 or less grammar fuel in formal models; the C++ recurrence itself is unfuelled.

## Root-specific consequence

The actual blank-start root enters AA with polynomial P=1. If its deterministic phase sequence never has 303 consecutive pending decisions, the root is nonhalting. Conversely, any genuine halt requires such a streak. The finite result does not establish that this streak is impossible, nor that any occurrence necessarily causes a halt.

This turns the unbounded root problem into a concrete arithmetic avoidance question on the polynomial/suffix system. At clean boundaries, only 457 suffixes are possible provided all preceding pending streaks were <=302. Agent22 and Agent39 established the stronger uniform criterion: every pending return through the first 302 successful transitions emits only U, so the residue inducing 303 consecutive pending decisions is simply P=0 mod X^303, independent of the suffix. Avoidance of this single residue at every genuine clean boundary is sufficient for nonhalting. Unlike a local tape pattern restriction, this involves a global polynomial condition. See [the valuation bridge](../agent39-f368-batch/README.md).

## Formalization and exact proof boundary

The compact certificate uses [F368IndexedRows.lean](F368IndexedRows.lean), [F368Packed302Data.lean](F368Packed302Data.lean), 29 group files and [F368Packed302.lean](F368Packed302.lean). It encodes every clean successor index in nine bits (indices 0–456), using source-sound packed run evaluation rather than linear search through the 457-element roster for each edge. All pending edges up to depth 302 are checked, including pure-U output and the first pending output's length and B/b lead; 40 first-pending outputs have length 1, 416 have length 2, one has length 3. The generator [f368_packed302_generate.cjs](f368_packed302_generate.cjs) is untrusted: every proposed index and every pending transition is checked in Lean. Regenerate via Node.js in the dossier directory. The generic indexed checker passed local Lean 4.36.0-rc2. Original-source [CI 46305220243](https://github.com/FlareZ123/bb6/actions/runs/46305220243) accepted the first 16-row group and its axiom audit. The full original-source aggregate and primitive completion corollary [F368Packed302Root.lean](F368Packed302Root.lean) were attempted in [CI 46305662455](https://github.com/FlareZ123/bb6/actions/runs/46305662455). All 29 groups and `packed302_safe` compiled, but `packed302_first_pending` failed on a Boolean lemma name; commit `c32e9c1ee5f19900d06c25ca5d7959ec0011924f` repairs that error and a new audit was dispatched. The full primitive completion gate is not yet accepted. The conditional source bridge in [F368Packed302Conditional.lean](F368Packed302Conditional.lean) retains the precise root-specific statement:

    B := every successful finite packed orbit prefix from P=1, AA,
         ending at pending counter 0 has P not divisible by X^303.

The [state-dependent long-excursion refinement](F368-inner-excursions.md) extends the finite criterion to individual safe pairs through valuation 512 and gives a causal reduction for 35 inner seeds. The new [reciprocal address invariant](F368-reciprocal-address.md) gives a second exact representation of the successful prefix evolution; the all-time valuation avoidance claim B remains unproved. This result does not remove F368 from the roster or prove a global upper bound.
