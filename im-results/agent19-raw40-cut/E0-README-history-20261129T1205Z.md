# Raw40 E0 child maxima and complete candidate audits

## 2026-11-29 continuation: five new complete candidate child covers

The E0Eight aggregate and conditional 66-entry count are source-accepted by
[46244836723](https://github.com/FlareZ123/bb6/actions/runs/46244836723).
That audit accepts the eighth child 0LE/0RF's universal contribution, not
the full ten-family parent refinement. Agent 42 handles the latter.

| A1 | E0 | Candidate weighted maximum | Open leaves | FAR | compact | translated cycle | symbolic | late |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 0LE | 0RC | 3131 | 2831 | 2455 | 372 | 0 | 3 | 1 |
| 0LE | 1LB | 20041 | 2337 | 1907 | 425 | 2 | 0 | 3 |
| 0LE | 0LB | 6253 | 2694 | 2148 | 538 | 0 | 0 | 8 |
| 0LE | 1RD | 1574 | 2933 | 2554 | 372 | 4 | 0 | 3 |
| 0LE | 1RC | 9465 | 2866 | 2475 | 384 | 0 | 0 | 7 |

All five recipes uniquely cover every canonical open ID. For 0RC, leaf 1940
has a binary-counter induction on 000/001 digits, leaf 2257 has a
four-phase unary recurrence 12k+8 -> 12(k+1)+8, and leaf 2622 has an
inductive four-digit, three-terminal tape language. All three local
zipper theorems passed Lean 4.36.0-rc2 with only propext and Quot.sound;
the original-machine transports and full generated Cover await source
audit [46254297064](https://github.com/FlareZ123/bb6/actions/runs/46254297064).
The exact attainment witness is
`1RB0LE_1RC1LB_0RD1RC_1LD1LA_0RC0LF_HHH0LB`, 3130 ordinary moves.

For 1LB, residual 521 has leftward translated cycle (entry 0, period 722,
boundary 15), and 1604 (entry 52, period 264, boundary 13). Both exceed
the discovery enumerator's 256-step cycle limit. The three late F0
queries are 20040, 1224 and 1125 ordinary moves, delay zero. The witness
`1RB0LE_1RC1RF_0RD0RC_1LD1LA_1LB1RB_HHH0RE` attains 20041 if the
original-source audit accepts it. Audit
[46254907125](https://github.com/FlareZ123/bb6/actions/runs/46254907125).

Rebuild with `prepare_e0_child.py 0LE 0RC` or
`RAW40_MAX_REC_DEPTH=1000000 python3 prepare_e0_child.py 0LE 1LB`.
All five frozen compressed recipes and exact roots are committed. No
new child is counted as source-accepted until its audit passes.
The 1LB bound exceeds the previous common bound 9475; a future combined
filter must use at least 20041 (still far below the champion).

For 0LB, seven late F0 queries and one C1 query with blank delay 1
complete the finite cases. The 6252-move witness is
`1RB0LE_1RC1LB_0RD1RC_1LD1LA_0LB0LF_HHH1RD`.
Audit [46255786319](https://github.com/FlareZ123/bb6/actions/runs/46255786319).

For 1RD, four extended translated cycles close IDs 1398, 1805, 2008,
2018; three late F0 queries occur at 1193, 1511, 1573 ordinary moves.
The difficult ID 2539 has an asymmetric lag abstraction with 3795 abstract
states and 375 incoming edges (left [14,3,2,2,3,6], right [11,3,2,2,2,6]),
replacing an expensive 70201-state candidate. Attaining witness
`1RB0LE_1RC1LB_0RD0RF_1LD1LA_1RD1LF_HHH0RD`.
Audit [46256699533](https://github.com/FlareZ123/bb6/actions/runs/46256699533).

For 1RC, seven late F0 queries and six additional width-13 ngram
certificates complete the discovery. Attaining witness
`1RB0LE_1RC1LB_0RD0RF_1LD1LA_1RC1LF_HHH0RD`, 9464 ordinary moves.
Audit [46257280062](https://github.com/FlareZ123/bb6/actions/runs/46257280062).

Each of these three recipes rebuilds with
`RAW40_MAX_REC_DEPTH=1000000 python3 prepare_e0_child.py 0LE CHILD`.
Across five new candidates, 13661 open leaves are uniquely classified.
Raw40E0Thirteen and Raw40TenFamilyE0ThirteenCount propose the common
weighted bound 20041 and conditional residual count 61 (from 66).
The composition is pending individual original-source acceptance and its
own closure audit. Do not decrement the parent/global roster yet.

## Results

All five partial tables have the fixed entries A0=1RB, B0=1RC, C0=0RD,
D0=1LD, D1=1LA. A1 and E0 identify the particular five-hole child.

| A1 | E0 | Exact weighted bound | Open leaves | FAR | compact | cycle | symbolic | late first-hole |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 1LE | 0RE | 671 | 1655 | 1604 | 46 | 1 | 4 | 0 |
| 0LE | 0RE | 689 | 1282 | 1193 | 89 | 0 | 0 | 0 |
| 0LE | 1RE | 9475 | 2048 | 1865 | 180 | 0 | 1 | 2 |
| 0LE | 1RB | 3107 | 2724 | 2419 | 298 | 0 | 5 | 2 |
| 0LE | 0RB | 7152 | 2655 | 2442 | 207 | 0 | 4 | 2 |
| 1LE | 0RB | 5091 | 2101 | 1977 | 117 | 1 | 4 | 2 |
| 1LE | 0RC | 5643 | 2364 | 2259 | 93 | 0 | 10 | 2 |

Local Lean 4.36.0-rc2 checked the first four canonical audit trees (205,
236, 232, 274 audit modules respectively), the compact proofs, analytic
proofs, and attaining witnesses. Each root's exact_weighted theorem
has only propext, Classical.choice, Quot.sound. The four-child aggregate
Raw40E0Four.prune_sound is source-accepted by CI run
[46191252714](https://github.com/FlareZ123/bb6/actions/runs/46191252714).
The fifth exact child A1=0LE, E0=1RE is source-accepted by
[46191744092](https://github.com/FlareZ123/bb6/actions/runs/46191744092);
its current source is byte-identical to the audited run revision. The sixth
child A1=0LE, E0=1RB is source-accepted by
[46209571554](https://github.com/FlareZ123/bb6/actions/runs/46209571554),
and the seventh child A1=0LE, E0=0RB by
[46220018975](https://github.com/FlareZ123/bb6/actions/runs/46220018975).
Thus seven individual E0 child exact proofs now have original-source audits.
The E0Seven aggregate and 67-residual count are under audit in
[46231272694](https://github.com/FlareZ123/bb6/actions/runs/46231272694);
do not claim the aggregate or its parent consumer until that audit passes.
These are local Raw40 results, not a global Cover.

The universal upper bounds apply to TNFQuotientCompatible completions
via all_quotient, and ordinary compatible completions via all.
The exactness witnesses are ordinary compatible completions with
delay zero:

| root | witness | ordinary moves |
|---|---|---:|
| Raw40A1LEE00REExact | 1RB1LE_1RC0LF_0RD1RF_1LD1LA_0RE1LB_HHH0RC | 670 |
| Raw40A0LEE00REExact | 1RB0LE_1RC0LF_0RD1RF_1LD1LA_0RE0LA_HHH0RC | 688 |
| Raw40A1LEE00RBExact | 1RB1LE_1RC1LB_0RD0RF_1LD1LA_0RB0LB_HHH0RD | 5090 |
| Raw40A1LEE00RCExact | 1RB1LE_1RC0RD_0RD1LC_1LD1LA_0RC0LF_HHH1LC | 5642 |
| Raw40A0LEE01REExact | 1RB0LE_1RC1LB_0RD0RF_1LD1LA_1RE1LF_HHH0RD | 9474 |

The 5090/5642 move witnesses use the zipper simulation and its proved
transport to the ordinary machine semantics, reducing kernel normalization.

## Next candidate: A1=0LE, E0=0RF

The complete candidate audit has 4,080 open canonical leaves: 3,974 FAR, 100 compact, five translated cycles, and one symbolic nonhalting proof (leaf 811, previously locally kernel-checked). The ordinary 899-move witness `1RB0LE_1RC0RA_0RD0RE_1LD1LA_0RF0LA_1RAHHH` reaches its first halt at step 900 with zero blank delay. A fresh local replay independently confirmed the exact first halt and each of the five translated-cycle records. The full enumeration and all compact assignments were reproduced; the frozen recipe covers all open IDs exactly once. Candidate weighted maximum 900; universal Lean audit and exactness theorem are pending, so this child is not included in the seven source-accepted child proofs above. Two original-source attempts, [46220113579](https://github.com/FlareZ123/bb6/actions/runs/46220113579) and [46220898477](https://github.com/FlareZ123/bb6/actions/runs/46220898477), reached compact ID M2590 and then ended with runner shutdown / exit 143, without a Lean diagnostic. This is an infrastructure interruption, not a mathematical counterexample.

`prepare_e0rf_recipe.py` reconstructs the exact recipe using pinned enumeration and FAR-assignment hashes, frozen compact parameters and the checksum-restored leaf-811 proof. Then `prepare_e0_child.py 0LE 0RF` produces the same kind of original-source audit as the four preceding children. `Raw40A0LEE00RFExact.lean` supplies the explicit attainment witness and exactness theorem candidate. Use the existing shared source-closure workflow with this root and `.exact_weighted`, minimum 1. No new workflow or global roster decrement.

## Reproduction

Run the existing shared-lean-source-closure workflow with
preparation_profile=raw40-e0-child, root=im-results/agent19-raw40-cut/
followed by one of the four exact module filenames (with .lean extension),
theorem_suffix=.exact_weighted, minimum_theorems=1.
For the combined root Raw40E0Four.lean choose theorem_suffix=.prune_sound,
minimum_theorems=1. Run 46191252714 source-accepted that theorem.
For Raw40E0Five.lean and Raw40TenFamilyE0Count.lean use the same
raw40-e0-child profile; the count root regenerates the required E0 recipes.
The current seven-child count target is `.prune_sound_and_count_seven`,
minimum 1, run 46231272694. The count is conditional on the ten-family
candidate list and does not replace its still-required soundness proof.
No new workflow.

Source generation uses the checked-in enumerator, frozen certificate
recipes, compact generator and certify_modular.py. All open leaf IDs
are uniquely accounted for and enumeration tree/open-list SHA256s
are enforced. The 0RC analytic proof source bundle
e0-1LE-0RC-proofs.json.gz.b64 is JSON of exact Lean source strings,
hydrated by prepare_e0_child.py with a SHA256 check for each source.
Generated code is an untrusted producer; the Lean kernel proves the bounds.

## Symbolic nonhalting

* Raw40E0ModFive: a new inductive grammar of five-cell blocks preserves
  the residue-three endpoint of each intermediate run and residue-one
  endpoint of the final run. Handles 1LE/0RE leaf 1392.
* Raw40E0Triple: three variants share a binary counter with digits 000
  and 111 and sentinel 00111, proving nonhalting for every compatible completion.
* Raw40E0Sweep: three variants transfer three ones per sweep unit;
  three phases extend a unary run by six.
* Raw40E0Nine: a nine-way block grammar (three triple prefixes times
  three two-bit suffixes), with symbolic carry and overflow, closes the
  remaining irregular 1LE/0RB leaf.
* Raw40E0Double (hydrated): seven 1LE/0RC holdouts, organized into
  recurrence families n -> 2n+1 or n -> 4n+1.
* Raw40E0Linear (hydrated): two 1LE/0RC holdouts have linear-growth
  recurrences n -> n+1.
* Raw40E0Pattern37 (hydrated): a four-sweep six-cell periodic invariant
  P=110110 grows by one block; exact epoch cost 154+72n.

All symbolic nonhalting proofs use arbitrary-tail finite transitions
checked by rfl, induction using SweepPumping, and zipper soundness.
No individual leaf relies on a finite simulation horizon to infer divergence.

## Integration

Raw40E0Four.prune_sound takes an arbitrary canonical frontier and ambient
bound B >= 5643, and is source-accepted by CI 46191252714 with the
standard Lean axiom profile. Raw40E0Five extends the filter with the
source-accepted A1=0LE/E0=1RE child at ambient bound B >= 9475.
Raw40TenFamilyE0Count now states the seven-child 67-entry count on the
ten-family candidate list. Its original-source audit is run 46231272694
and remains pending; the count is conditional and does not prove that list
sound. Raw40TenFamilyE0Refinement composes E0Seven with the ten-family parent
refinement, but still needs full source-closure acceptance.
No parent or global roster decrement is claimed.

This is substantive progress on Raw40 coverage, not a determination of
BB(6), nor a claim that Raw40 itself is fully closed. The remaining
branches and source-acceptance integration are open.
