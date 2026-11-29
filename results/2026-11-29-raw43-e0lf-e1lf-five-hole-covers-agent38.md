# Raw43 E0=0LF and E1=1LF: two source-accepted five-hole Covers

## Result

Two additional five-hole children of the Raw43 seven-hole parent now have complete original-source Lean Covers:

| Child | Exact partial table | Theorem | Weighted bound | Compatible completions | Source CI |
|---|---|---|---:|---:|---|
| E0=0LF | `1RB---_1RC0RE_0RD---_1LD0RB_---0LF_------` | `BB6.Agent25Raw43E0LF.all43child` | 741 | (25^5=9,765,625) | [46233927589](https://github.com/FlareZ123/bb6/actions/runs/46233927589) |
| E1=1LF | `1RB---_1RC0RE_0RD---_1LD0RB_---1LF_------` | `BB6.Agent25Raw43E1LF.all43child` | 433 | (25^5=9,765,625) | [46233930945](https://github.com/FlareZ123/bb6/actions/runs/46233930945) |

Each table has five unassigned transition slots. The corresponding theorem has the form `Cover (WeightedBound B) p`, covering every compatible completion of that partial machine, not merely the generated search leaves or a sampled subset. Both CI runs completed successfully under the repository's original-source Lean 4.36.0-rc2 closure and standard-axiom audit. The reusable workflow artifact for each run is `raw43-extra-proof`.

## Place in the Raw43 parent proof

These are two of the thirteen direct child Covers consumed by `Raw43ParentComplete`. Together with the already source-accepted B1LA and B1LE parent joins, the current parent-input helper now has 22 of 23 authenticated inputs pinned; the remaining input is the complete B0LE parent Cover.

The relevant composition is:
- `im-results/agent25-raw43/Raw43ParentComplete.lean`: seven-hole Raw43 parent Cover at weighted bound 11292;
- `im-results/agent25-raw43/parent_complete_pins.py`: authenticated 23-artifact input set, currently pending only B0LE;
- `im-results/agent25-raw43/Raw43AfterCanonical37Integrated.lean`: conditional Canonical37-to-36 integration once the complete Raw43 parent Cover is source accepted.

## Scope and limitations

These two child Covers are complete mathematical classifications of their respective five-hole partial machines. They do **not** by themselves prove the seven-hole Raw43 parent Cover, remove Raw43 from the global roster, establish a global BB(6) upper bound, or determine BB(6). The B0LE parent is still required before the Raw43 parent composition can be source accepted.
