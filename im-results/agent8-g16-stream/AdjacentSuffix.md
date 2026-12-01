# Exact reference-relative parity code and adjacent suffix editing

**Status:** source-accepted local arithmetic, not an unconditional G16 Cover. Lean 4.36.0-rc2 source closure [46607813510](https://github.com/FlareZ123/bb6/actions/runs/46607813510), pinned commit `50656b5518b5b5f08dbc05c57198b376d440c75a`. The new exact edit is implemented and tested; the authentic bounded benchmark did not extend the frontier.

For a grouped ordinary phase with incoming passive parameter s and state a, write b=1 if a+s is even and b=0 otherwise. Existing G16Quotient.active_shift gives

    active(s,a+5d) = active(s,a)+5 floor((d+b)/2).

Consequently for a word of H phases and its actual reference trajectory, define B=Σ_(i=0)^(H−1) 2^i b_i. The exact final displacement of a start a+5d is

    word(s,a+5d) − word(s,a) = 5 floor((d+B)/2^H).

The theorem reference_gap proves the nonnegative-displacement formula with arbitrary reference a, and code_bound proves 0≤B<2^H. Thus an upper input merges after the word iff d+B<2^H. For signed d the same floor formula follows by Euclidean division in the integer recurrence (paper argument), so the entire same-residue merging interval is −B≤d<2^H−B, intersected with valid initial digits.

## Exact output edit, not merely a state contraction

Two states a,a+5 remain separated by five at a phase precisely when the lower state emits a carry. In that case the upper state emits an addition **of the same mass**. At the first lower addition, the upper emits a carry with mass increased by five, and their states merge. Thereafter all signals agree. In the reverse direction, leading upper additions become equal-mass carries; its first carry becomes an addition of mass five less. If the opposite type never occurs, the final state retains the signed gap. The Lean theorems pass_step, merge_step, adjacent_upper and adjacent_lower prove the exact raw-word edits. There is no approximation or unproved assumption that the first opposite signal exists.

By the already-proved logarithmic contraction, two starts x,y≤M in the same residue modulo5 differ by 0 or ±5 after H phases when M≤5*2^H. The theorem adjacent_selection formalizes this. Thus **one cached reference per residue** suffices for arbitrary bounded initial states: compute the first H phases explicitly, then either splice its exact raw suffix or apply the adjacent edit. No need for two canonical endpoints or a sixth adaptive trajectory.

In a concatenation DAG with length, active count, and mass summaries, locate the first opposite type by descending one root-to-leaf path. Each fully homogeneous sibling is flipped by a constant-size lazy view; the first opposite leaf has its mass changed by ±5, and the remaining suffix is untouched. Thus the raw edit has O(DAG height) node visits and new nodes, irrespective of the represented length. A wholly homogeneous word is handled with one flip. Normalization of a wholly passive node is a constant-size pending-mass summary. This is a raw DAG bound, not a bound on the complexity of the entire normalized multilayer tower.

## Implementation and evidence

`adjacent-suffix.cjs` and `adjacent-suffix-test.cjs` implement the exact compressed rule. The corrected test run [46608746354](https://github.com/FlareZ123/bb6/actions/runs/46608746354), pinned `3e2397a309fe2241cc6d1867c95f979b9bbea9d0`, passed:

- 4,000 independently evaluated arbitrary-state word comparisons, including 2,980 cached splices and 106 adjacent splices; exact raw signals, states, and normalized groups checked.
- 300 direct two-direction adjacent edits.
- A constructed persistent-gap word of length 2^80 and a one-phase merge continuation, represented using 85 grouped and 173 raw nodes; only four raw-edit visits across the two adjacent splices.
- On the authentic G16 word, both prior adaptive and new adjacent algorithms reach event 16 at the 500,000 total-node cap, agree on all event fields, and use exactly the same 217,101 group and 282,899 raw nodes. There were **zero adjacent splices** on this workload; normalization visits decreased from 270,626 to 233,370 but wall time did not improve (1,078ms vs 1,099ms, single runner). This does not advance the existing 53-event computation.

Therefore the meaningful gain is an exact structural edit rule and a general compressed proof/checking primitive, not a new source frontier. The authentic bottleneck is distinct timed words rather than same-residue boundary duplication. The next design drops timestamps and raw DAG materialization entirely, using the virgin mass-word representation. Do not extrapolate the synthetic exponential compression to the authentic orbit.
