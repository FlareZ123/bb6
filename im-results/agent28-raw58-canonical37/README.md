# Raw58 candidate for Canonical37 → Canonical36

**Status: prepared, not yet Lean-compiled.** Do not claim a 37→36 reduction until the membership workflow succeeds.

## Mathematical input

Raw58 is the six-hole parent

```
1RB---_1RC---_0RD---_1LD1RE_---0RA_------
```

Its complete original-source Cover is accepted at weighted bound **3,055,746** by run [45762057732](https://github.com/FlareZ123/bb6/actions/runs/45762057732), artifact [15090715339](https://github.com/FlareZ123/bb6/actions/runs/45762057732/artifacts/15090715339), `raw58-parent-proof`. The common global weighted threshold is 6,766,859, so the local Cover lifts monotonically.

The old Canonical64 integration contains a unique-membership check for Raw58, but that does not prove membership in the newer Canonical37 roster. The current gate therefore checks the same literal against all three live stages: Canonical40, Canonical38 after Raw39/Raw112, and Canonical37 after Raw47.

## Source files

- `Raw58Canonical37Membership.lean`: exact `decide` checks for root, unique membership in `roster40`, `roster38`, and `roster37`, and distinctness from Raw47.
- `Raw58Canonical36Conditional.lean`: if the membership gate compiles, removes Raw58 from `roster37`, proves a 36-entry roster, and exposes a conditional exactness theorem using the accepted Raw47 Cover plus the 36 retained Covers.
- `.github/workflows/agent28-raw58-after-canonical37.yml`: thin consumer. It downloads the accepted Canonical37 kernel closure and Raw58 parent proof, compiles the exact membership and conditional successor, and audits axioms.

## Acceptance gate

Dispatch the workflow with the run ID that actually exports `canonical37-kernel-closure` (currently the producer run is 46305454730 and was still in progress at the time this note was written). The Raw58 artifact run defaults to 45762057732.

A successful run establishes the exact Canonical37 membership and a conditional 37→36 quotient successor. A failed `decide` membership check means Raw58 is not in that roster and the graft must be abandoned. The successor remains conditional on the Raw47 parent Cover and the 36 residual Covers; it is not an unconditional BB(6) upper bound.
