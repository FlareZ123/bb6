# Raw40 E0 child maxima and complete candidate audits

## Results

All five partial tables have the fixed entries A0=1RB, B0=1RC, C0=0RD,
D0=1LD, D1=1LA. A1 and E0 identify the particular five-hole child.

| A1 | E0 | Exact weighted bound | Open leaves | FAR | compact | cycle | symbolic | late first-hole |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 1LE | 0RE | 671 | 1655 | 1604 | 46 | 1 | 4 | 0 |
| 0LE | 0RE | 689 | 1282 | 1193 | 89 | 0 | 0 | 0 |
| 1LE | 0RB | 5091 | 2101 | 1977 | 117 | 1 | 4 | 2 |
| 1LE | 0RC | 5643 | 2364 | 2259 | 93 | 0 | 10 | 2 |

Local Lean 4.36.0-rc2 checked all four canonical audit trees (205, 236,
232, 274 audit modules respectively), the compact proofs, analytic
proofs, and attaining witnesses. Each root's exact_weighted theorem
has only propext, Classical.choice, Quot.sound. This local run imports
the existing compiled dependencies from the accepted Canonical77 artifact;
fresh pinned-source CI acceptance remains separate.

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

The 5090/5642 move witnesses use the zipper simulation and its proved
transport to the ordinary machine semantics, reducing kernel normalization.

## Fifth child: A1=0LE, E0=0RF

The complete candidate audit has 4,080 open canonical leaves: 3,974 FAR, 100 compact, five translated cycles, and one symbolic nonhalting proof (leaf 811, previously locally kernel-checked). The ordinary 899-move witness `1RB0LE_1RC0RA_0RD0RE_1LD1LA_0RF0LA_1RAHHH` reaches its first halt at step 900 with zero blank delay. A fresh local replay independently confirmed the exact first halt and each of the five translated-cycle records. The full enumeration and all compact assignments were reproduced; the frozen recipe covers all open IDs exactly once. Candidate weighted maximum 900; universal Lean audit and exactness theorem are pending, so this child is not included in the four accepted local bounds above.

`prepare_e0rf_recipe.py` reconstructs the exact recipe using pinned enumeration and FAR-assignment hashes, frozen compact parameters and the checksum-restored leaf-811 proof. Then `prepare_e0_child.py 0LE 0RF` produces the same kind of original-source audit as the four preceding children. `Raw40A0LEE00RFExact.lean` supplies the explicit attainment witness and exactness theorem candidate. Use the existing shared source-closure workflow with this root and `.exact_weighted`, minimum 1. No new workflow or global roster decrement.

## Reproduction

Run the existing shared-lean-source-closure workflow with
preparation_profile=raw40-e0-child, root=im-results/agent19-raw40-cut/
followed by one of the four exact module filenames (with .lean extension),
theorem_suffix=.exact_weighted, minimum_theorems=1.
For the combined root Raw40E0Four.lean choose theorem_suffix=.prune_sound,
minimum_theorems=1. No new independent workflow is required.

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
bound B >= 5643, and preserves its coverage disjunction while removing
these four partial tables. It is locally kernel-checked with standard
axioms only. It can be applied directly to a larger existing Raw40 cut.
The ten-family count of 74 remaining is not re-asserted here as a
source-accepted theorem; after that parent is accepted, prune and count
the actual list. These four E0 children are outside its ten A1 families.

This is substantive progress on Raw40 coverage, not a determination of
BB(6), nor a claim that Raw40 itself is fully closed. The remaining
branches and source-acceptance integration are open.
