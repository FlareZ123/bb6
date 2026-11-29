# Raw17 D1=0RE subtree cut

Status: source-accepted intermediate refinement; the full parent Cover is still open.

## Exact parent

The parent is the Raw17 branch with B1=0LC, C1=0RD, D0=0RD, D1=0RE:

```text
1RB---1RC0LC1LB0RD0RD0RE------------
```

- Cut: 5 states (A–E)
- Holes: 5
- First query: E0, after 7 steps (slot 8)
- Search: depth 3, scanner limit 1,000, weighted bound 1,000

## Accepted source check

- Workflow run: [46234018370](https://github.com/FlareZ123/bb6/actions/runs/46234018370)
- Artifact: `multiparent-raw17_0lc_0rd_0rd_0re-cut-certified` (ID `15298914428`)
- Artifact SHA-256: `dcc1e9ec300a491bb48b3b36c5ec7c1b4a943229a19dc17a1a86a809ed168d73`
- Lean: 4.36.0-rc2
- Source closure: 81 project modules compiled successfully
- Generated root: `BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re.parent_refinement`
- Axiom profile for the generated declarations: `[propext, Classical.choice, Quot.sound]`; no `sorryAx` or `native_decide` was accepted.

The exact cut summary is:
- 480 unresolved frontier cylinders
- weighted frontier mass 300,000
- 96 state-closure leaves and 25 split nodes
- no cycle, last-hole, or bounded leaves
- 20/24 first-level E0 children have complete Covers; the parent Cover is not emitted.

## Exact accepted declarations and remaining premises

The selected root's axiom audit printed these fully qualified declarations:

```lean
BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re.frontier_count :
  frontier.length = 480

BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re.frontier_mass :
  openMass 5 5 parentCut = 300000

BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re.parent_refinement
  (T : Nat) (hT : 1000 ≤ T)
  (hrest : ∀ e ∈ frontier, ∀ m, compatible e.2 m → WeightedBound T m)
  (m : Machine) (hm : compatible parent m) :
  WeightedBound T m
```

Here `frontier` is the generated 480-element residual list. The only remaining mathematical premise is `hrest`: prove the requested weighted bound for every machine compatible with each residual cylinder. `hT` is the monotonicity side condition. The run did **not** emit `parent_cover`, because the frontier is nonempty.

- Exact root source revision checked: `a2874795a75a4e152702ee31d55e6470837e9112` (the workflow's `source_ref`, written to `proof-targets.txt`).
- All three fully qualified declarations above depend only on `[propext, Classical.choice, Quot.sound]`; no `sorryAx` or `native_decide` was accepted.

## Remaining E0 children

| E0 move | Residual cylinders | Open mass |
|---|---:|---:|
| 0LF | 48 | 30,000 |
| 0RF | 24 | 15,000 |
| 1LF | 216 | 135,000 |
| 1RF | 192 | 120,000 |

All E0 moves to existing states A–E are closed. Only moves introducing the fresh state F remain open.

## Updated frontier and next cut

The E0=0RF child has now been cut separately and source-accepted; see [the detailed 0RF subtree report](Raw17_0Lc_0Rd_0Rd_0Re_0Rf.md). That subroot has 24 residual cylinders, with only F0=1LE still open.

The next exact subroot is:

```text
1RB---1RC0LC1LB0RD0RD0RE0RF---1LE---
```

Its next first-hole query is F1 after 10 steps (slot 11). The other three open E0 children of this parent remain 0LF (48 residuals), 1LF (216), and 1RF (192). This dossier remains intermediate evidence, not an unconditional Raw17 Cover or a Canonical38 membership result.
