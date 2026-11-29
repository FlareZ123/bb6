# Raw19 C1=0LB subtree cut

Status: source-accepted conditional refinement; not yet a complete Cover.

## Exact parent

```text
1RB---1RC---0LC0LB------------------
```

- Cut: 3 states (A–C)
- Holes: 8
- First query: B1 after 4 steps (slot 3)
- Search: depth 4, scanner limit 1,000, weighted bound 1,000

## Accepted source check

- Workflow run: [46236776407](https://github.com/FlareZ123/bb6/actions/runs/46236776407)
- Artifact: `multiparent-raw19_0lb-cut-certified` (ID `15299942976`)
- Artifact SHA-256: `48e83544de32130520365f63a69436f930f64e4d64c88f91c1e8e593aeddc83e`
- Exact root source revision: `ebd77827ff551a379792169701c9084b5df4426a`
- Lean source closure: 74 project modules compiled successfully
- The new root-scoped axiom gate passed and preserved `proof-axioms.txt`.

The exact root declarations include:

```lean
BB6.Agent1Raw19_0Lb.frontier_count : frontier.length = 6920
BB6.Agent1Raw19_0Lb.frontier_mass : openMass 8 3 parentCut = 15243750000

BB6.Agent1Raw19_0Lb.parent_refinement
  (T : Nat) (hT : 1000 ≤ T)
  (hrest : ∀ e ∈ frontier, ∀ m, compatible e.2 m → WeightedBound T m)
  (m : Machine) (hm : compatible parent m) :
  WeightedBound T m
```

The only remaining mathematical premise is `hrest` over the 6,920 residual cylinders. The root emitted 11 first-level child Covers:
`child_cover00`, `child_cover01`, `child_cover02`, `child_cover06`, `child_cover07`, `child_cover08`, `child_cover13`, `child_cover14`, `child_cover18`, `child_cover19`, and `child_cover20`.
All 14 reported root declarations (these 11 plus the three above) have only `[propext, Classical.choice, Quot.sound]`. No `parent_cover` was emitted.

## Remaining first-level frontier

The scanner summary is `counts 6920 0 508 12 337 0` and `masses 15243750000 0 123037109375 2929687500 11377343750 0`. The five open B1 branches are:

| Index | Move | Residuals | Per-representative open mass |
|---:|---|---:|---:|
| 12 | 1LA | 684 | 1,321,875,000 |
| 9 | 0RD | 816 | 637,500,000 |
| 3 | 0LD | 1,168 | 900,000,000 |
| 21 | 1RD | 1,888 | 1,387,500,000 |
| 15 | 1LD | 2,364 | 1,715,625,000 |

The four D-state branches have multiplicity 3 (D is the fresh state); the 1LA branch has multiplicity 1. Thus the weighted frontier mass is
`1,321,875,000 + 3 × (637,500,000 + 900,000,000 + 1,387,500,000 + 1,715,625,000) = 15,243,750,000`.

## Next cut

The smallest fresh-state branch by both residual count and per-representative mass is B1=0RD (816 residuals, mass 637,500,000). Its exact child table is:

```text
1RB---1RC0RD0LC0LB------------------
```

After B1=0RD, the head moves right onto the cell written 1 by B0; the next query is D1 after 5 steps (slot 7). The next targeted cut should use `cut=4`, `holes=7`, `query_steps=5`, and `query_slot=7`.

The other open branches are B1=0LD, 1LA, 1LD, and 1RD. In particular, 1LA returns to the already assigned A0 transition and likely needs cycle/translation reasoning rather than a simple first-hole split.
