# Raw17 D1=0RE, E0=0RF subtree cut

Status: source-accepted conditional refinement; not yet a complete Cover.

## Exact parent

```text
1RB---1RC0LC1LB0RD0RD0RE0RF---------
```

- Cut: 6 states (A–F)
- Holes: 4
- First query: F0 after 8 steps (slot 10)
- Search: depth 3, scanner limit 1,000, weighted bound 1,000

## Accepted source check

- Workflow run: [46235235431](https://github.com/FlareZ123/bb6/actions/runs/46235235431)
- Artifact: `multiparent-raw17_0lc_0rd_0rd_0re_0rf-cut-certified` (ID `15300276185`)
- Artifact SHA-256: `48d421bef657b2fdf7fd0a984b54196219101e11feaa4ff9e3f2948113446676`
- Exact root source revision: `c7e0264ccc4b4a75224861ca97bfdac435172050`
- Lean source closure: 82 project modules compiled successfully

The exact root declarations were:
- `BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re_0Rf.frontier_count : frontier.length = 24`
- `BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re_0Rf.frontier_mass : openMass 4 6 parentCut = 600`
- `BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re_0Rf.parent_refinement`

The refinement theorem has the exact interface:

```lean
(T : Nat) (hT : 1000 ≤ T)
(hrest : ∀ e ∈ frontier, ∀ m, compatible e.2 m → WeightedBound T m)
(m : Machine) (hm : compatible parent m) : WeightedBound T m
```

The root also emitted these 23 first-level child Covers:
`BB6.Agent1Raw17_0Lc_0Rd_0Rd_0Re_0Rf.child_cover00`,
`child_cover01`, `child_cover02`, `child_cover03`, `child_cover04`, `child_cover05`,
`child_cover06`, `child_cover07`, `child_cover08`, `child_cover09`, `child_cover10`,
`child_cover11`, `child_cover12`, `child_cover13`, `child_cover14`, `child_cover15`,
`child_cover17`, `child_cover18`, `child_cover19`, `child_cover20`, `child_cover21`,
`child_cover22`, and `child_cover23` (index 16 is the only open branch). All 26 reported root declarations (the three above plus these 23 child Covers) had only `[propext, Classical.choice, Quot.sound]`. The frontier is nonempty, so no `parent_cover` was emitted. The run predates the new root-scoped workflow gate; its exact root reports were inspected directly. Subsequent runs will be gated automatically.

## Frontier

The scanner summary is `counts 24 0 46 0 3 0` and `masses 600 0 0 0 0 0`:
- 24 unresolved frontier cylinders, weighted mass 600
- 46 state-closure leaves
- 3 split nodes
- no cycle, last-hole, or bounded leaves

23/24 first-level F0 moves have complete Covers. The sole open move is index 16, which decodes to F0=1LE (write 1, move left, next state E). It retains all 24 residual cylinders.

## Next cut

The next exact parent is:

```text
1RB---1RC0LC1LB0RD0RD0RE0RF---1LE---
```

After F0=1LE, the head returns to the E0 cell, executes E0=0RF again, and moves right onto the F0 cell now written as 1. The next query is therefore F1 after 10 steps (slot 11). The next targeted cut should use `query_steps=10`, `query_slot=11`, `cut=6`, and `holes=3`.
