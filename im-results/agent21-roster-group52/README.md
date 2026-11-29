# Community group 52: exact rooted merger and weighted bound transport

**Status:** the generic weighted-bound adapter and the group-52 root module have both passed original-source CI. The 18 printed theorem profiles are source-closed; the result remains an intermediate certificate, not a machine verdict, a complete parent Cover, or a Canonical37 decrement.

## Mathematical statement

In the pinned 515-group community roster, group 52 has four literal table views. The existing rooted merger forest connects all four through three exact finite-prefix joins:

| Member | Literal | Weighted blank-delay surcharge |
|---:|---|---:|
| 0 (dominator) | `1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF` | 0 |
| 1 | `1RB---_0LC0LB_1LE0RD_1LE0RA_1RF0LD_1RC0RF` | 0 |
| 2 | `1RB0LD_1LC0RD_1LA0LC_1RB0LE_1LF---_0RA0RF` | 1 |
| 3 | `1RB0LE_1LC0RA_1LD0LC_1RB0LA_1LF---_0RD0RF` | 0 |

The common canonical transition table in the merger JSON uses `-1` for halt and `0..23` for instructions. The Lean `RosterWitness` encoding uses `0` for halt and shifts each instruction by one; the exact translated table is `[2,1,15,10,23,4,15,12,20,11,19,0]`.

The rooted joins are:

| Directed edge | First literal reaches the common relative configuration after | Second literal reaches it after | Delay-adjusted dominance |
|---|---:|---:|---|
| 1 → 0 | 4 | 10 | (4+0\le10+0) |
| 2 → 0 | 0 | 9 | (0+1\le9+0) |
| 3 → 1 | 0 | 3 | (0+0\le3+0) |

Each edge includes an exact state permutation and orientation map. The Lean `Valid` decision checks both full transition-table conjugacies and equality of the two canonical relative configurations, not merely equality of a short observed output word. The generic source theorem then transfers the exact halt clock and the weighted blank-tape bound.

## Certified target theorem

The root module is [Group52Witness.lean](Group52Witness.lean). Its intended source-level statement is:

```lean
all_weighted_bounds_group52 (B : Nat)
  (h0 : WeightedBound B (toAgent8Machine (literal member0))) :
  WeightedBound B (toAgent8Machine (literal member0)) ∧
  WeightedBound B (toAgent8Machine (literal member1)) ∧
  WeightedBound B (toAgent8Machine (literal member2)) ∧
  WeightedBound B (toAgent8Machine (literal member3))
```

Thus a single actual `WeightedBound` for member 0 supplies all four community-literal bounds, with the one-step surcharge on member 2 preserved exactly. The three implications follow the connected forest: member 1 from member 0, member 2 from member 0, and member 3 from member 1. The module also proves the exact zero-prefix delay upper bounds used by the source adapter, exposes exact halt-clock alignment for all three edges, and prints transitive axiom profiles for the validation, clock, delay, and bound theorems. Lower-level `Bounded` implications are retained as explicit intermediate lemmas.

## Evidence and limits

- Discovery data: `im-results/agent20-roster-merge/merges.json` (blob `72625e1a19dff020797cd960246c3ee0c253efec`) and `weighted.json` (blob `2969261d23b768cc25972f3e7434fce33c92a830`).
- Reusable semantics and transport: `RosterMerge.lean`, `RosterWitness.lean`, and the new `RosterWeighted.lean` in Agent20's directory. These provide the physical blank-tape conjugacy, exact halt-clock transfer, and generic `WeightedBound` adapter.
- The finite witness data is computationally decidable, but its theorem is intended to be checked by Lean's kernel against the pinned original `BB6.Coverage` source. No `native_decide`, external oracle, or unproved machine claim is intended.
- The generic `RosterWeighted.lean` dependency passed original-source closure in run 46295338688. The first group-52 root run (46296953331) exposed two syntactic clock-goal mismatches at the zero offsets; commit `85eb04c` normalizes those goals with `simpa`. The corrected root module passed original-source closure in [run 46297136997](https://github.com/FlareZ123/bb6/actions/runs/46297136997), satisfying the 18-profile threshold without `sorryAx`; the reported axioms are the standard `propext`, `Classical.choice`, and `Quot.sound`.
- Even after source acceptance, this only collapses four literal obligations to one conditional representative obligation. It does not establish a bound for member 0, classify the remaining members of the 515-group list, authenticate a Canonical37 address, or change the accepted global roster.

## Representative-machine decision programme

Member 0 (F301) remains unresolved. Its previous billion-transition simulation and cycle search are documented in [F301_exploration.md](F301_exploration.md). The new work replaces primitive simulation by two exact, clock-preserving reductions:

- [F301Section.lean](F301Section.lean), accepted in [original-source CI 46305319188](https://github.com/FlareZ123/bb6/actions/runs/46305319188) at commit `5b346f3a`. Four left cases and five right cases cover every A-section, including an arbitrary-length B1 sweep. The unique terminal pattern is `0 1^k 0 111` with primitive halt-attempt clock `k+5`. `blank_section_halt_iff_f301` proves equivalence to the literal's physical blank computation, and `all_group52_weighted_f301` conditionally transfers an all-time exclusion to all four group members.
- [F301Phase.lean](F301Phase.lean) further collapses the entire odd-head phase using the left prefix code `00`, `01`, `100`, `101`, `11`, with only `01` and `101` continuing. Each consumes at least two left bits, hence the left normalization always terminates. After ten primitive steps the blank root is the even phase with both stacks empty and right head pair `01`. `EvenHalt` is exactly the remaining primitive halting clock, including the ten-step offset. The phase definitions and the exact source bridge are now consumed by the successful triple-feeder audit below.

- [F301TripleFeeder.lean](F301TripleFeeder.lean), source-accepted in [CI 46315914491](https://github.com/FlareZ123/bb6/actions/runs/46315914491) at `e3f1f16f5d7f3478c85cff47a811aef02f30d9aa`, gives an exact earlier event: from any even phase with a triple-free tail, the next tail remains triple-free unless the current full right prefix is `01^k 00 11` (`k≥1`). Every such feeder forces a triple in the next even tail; if `k≥2` the following even step halts. Consequently the authentic blank halt implies finite reachability of a feeder, and a proof of `¬ FeederHit [] []` supplies all four weighted bounds at every B via `group52_weighted_of_no_feeder_triple301`. The proof is unbounded and source-checked; it is not a finite simulation or a claim that the feeder is absent.

- [F301Carry.lean](F301Carry.lean), source-accepted in [CI 46317529159](https://github.com/FlareZ123/bb6/actions/runs/46317529159) at `6f89b92aad7d41cc7251a60fc3c9e8a14575952b`, formalizes arbitrary-length binary carry transport. In near-to-far word notation, let (C=(0111)^c), (X=01), (F=(1001)^c), and write an even phase as ((l,t)) with full right stack (01t). The exact transitions are
  - ((C00l,00u) \to (l,X^{2c+2}u)) in (16c+8) primitive steps;
  - ((C00l,00u) \to (F101l,1u)) in (22c+13) steps;
  - ((C01,00u) \to (F101,101u)) in (22c+15) steps (overflow).
  Both suffixes are arbitrary: the source-certified carry/crossing does not assume any right-data invariant. These are local unbounded transitions, not yet an inductive origin-return theorem. Simulations suggest a full binary odometer with digit words 1100/1101 and short low-bit words 00/01, but the independent right excursion and return restoration still need proofs.

The remaining mathematical obligation is to exclude the earlier feeder on the actual two-stack orbit, or exhibit a halting feeder/terminal trajectory. A right-only phase abstraction still has spurious paths to the feeder; neither arbitrary left-stack choices nor finite-window overapproximations establish a decision. No machine verdict or global roster decrement is claimed.

## Reproduction

Use the existing manual source-closure workflow; no new workflow is introduced:

- workflow: `.github/workflows/shared-lean-source-closure.yml`
- root: `im-results/agent21-roster-group52/Group52Witness.lean`
- preparation profile: `coverage-generators` (unpacks the pinned `BB6Coverage` source and generates its source dependencies)
- theorem suffix: `group52`
- minimum printed theorem profiles: 18
- toolchain: Lean 4.36.0-rc2

For F301Section.lean, F301Phase.lean and F301TripleFeeder.lean use the same workflow and preparation profile, with theorem suffix `_f301` (eight targets), `_phase301` (seven targets) or `_triple301` (eight targets). The last source gate succeeded. For F301Carry.lean use the suffix `_carry301` (three targets); the source gate succeeded. The local Lean executable was reconstructed from the provided archive; local tests used copied source semantics because direct GitHub cloning was unavailable.
