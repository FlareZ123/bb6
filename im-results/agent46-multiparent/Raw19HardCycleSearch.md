# Raw19 C1=0LA / C1=0LB — bounded translated-cycle discriminator

**Status:** negative bounded search; no new Cover or BB(6) bound.

## Exact children

The retained Raw19 parent is A0=1RB, B0=1RC, C0=0LC. Its first unresolved transition is C1 at the first-hole query (t=3). The two prioritized children are:

- C1=0LA: `1RB---_1RC---_0LC0LA_------_------_------`
- C1=0LB: `1RB---_1RC---_0LC0LB_------_------_------`

## Search

Reused the existing `BB6.Agent46MultiParent.CycleWitness.valid` checker, which validates translated zipper-cycle certificates through `zipCycle`. For each fixed child, the Lean VM enumerated:

- entry: 0 through 32;
- period: 1 through 16;
- direction: left and right;
- boundary: −16 through 16.

This is 34,848 candidate tuples per child. The reproducible source is `Raw19HardCycleSearch.lean`.

**Lean 4.36.0-rc2 CI:** [run 46226123795](https://github.com/FlareZ123/bb6/actions/runs/46226123795), artifact `raw19-hard-child-cycle-search` (ID 15295933183, ZIP SHA-256 `8f9bfa8e3b5739e5bf67f0db0a3a5fdd8857b3c701b2391194a61ac3f9e521a3`). The workflow compiled 56 project modules from one root and the search output was:

- C1=0LA: `[]`
- C1=0LB: `[]`

The source closure's printed theorem profiles use only the standard Lean axioms; the workflow's `sorryAx` / `native_decide` gate passed.

## Interpretation and next step

Neither child has a simple translated zipper-cycle witness in this bounded parameter range. This is only a negative result for that certificate family and range; it does not show that either child can halt, nor that it is nonhalting. Do not enlarge the same search window blindly.

The next discriminating approach should be structural: split C1=0LA at its authentic A1 query and C1=0LB at its authentic B1 query, then use the existing Agent46CanonicalCut / Raw131Adapter machinery to measure residual mass and expose any children that match already-accepted FAR, one-return, or counter certificates. If that is not cheap, prioritize the separate Raw134 E0=0RF target rather than spending more compute on simple cycles.
