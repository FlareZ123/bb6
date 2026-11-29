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

## Representative-machine exploration\n\nMember 0 (F301) has a reproducible deterministic blank-tape run of (10^9) transitions without a halt. The run records 49,999,958 visits to state E, all on symbol 0, and 319,972 returns to the A0 macro-checkpoint. Its left frontier expands in a recurring gap pattern. These are computational observations only, not a nonhalting proof. See [F301_exploration.md](F301_exploration.md), [the C++ simulator](F301_exploration.cpp), [the exact cycle-search tool](F301_cyclecheck.cpp), and [the billion-step checkpoint summary](F301_1e9_summary.txt).\n\n## Reproduction

Use the existing manual source-closure workflow; no new workflow is introduced:

- workflow: `.github/workflows/shared-lean-source-closure.yml`
- root: `im-results/agent21-roster-group52/Group52Witness.lean`
- preparation profile: `coverage-generators` (unpacks the pinned `BB6Coverage` source and generates its source dependencies)
- theorem suffix: `group52`
- minimum printed theorem profiles: 18
- toolchain: Lean 4.36.0-rc2

The local Lean 4.36.0-rc2 executable was reconstructed and version-checked. A local repository source checkout was unavailable because direct GitHub DNS resolution failed; therefore the exact transitive source compile and axiom audit are delegated to the one targeted existing manual CI run. Until the dependency and this root run succeed, the weighted declarations remain pending source acceptance.
