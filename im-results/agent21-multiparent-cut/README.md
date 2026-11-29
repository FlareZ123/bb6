# Raw17 / Raw133 first-hole classification pilots

Status: this README preserves the original classification history. Current synthesis is in `im-results/agent1-multiparent-cut/Raw17-133.md`. The Raw17 B1=0LC/C1=0RD/D0=0RD six-hole subparent now has a complete source-accepted Cover (run 46243194908); the earlier D1=0LE/E0=0RF/F0=1LE inner investigation is subsumed and must not be rerun. Raw17 as a whole, Raw133, and Canonical38 membership remain open. The current disjoint sibling is D0=0RE (run 46246460565).


## Current status update (2026-11-29 09:20 UTC)

- Accepted nested Cover: `1RB---1RC0LC1LB0RD0RD---------------` (Raw17 B1=0LC, C1=0RD, D0=0RD). CI run [46243194908](https://github.com/FlareZ123/bb6/actions/runs/46243194908), artifact 15303585862. The exact root theorem is `BB6.Agent1Raw17_0Lc_0Rd_0Rd.parent_cover`; frontier count and weighted open mass are both zero, with 24 root declarations and only standard Lean axioms. It covers all 25^6 labelled completions of this partial table.
- This complete parent Cover subsumes the historical D1=0LE/E0=0RF/F0=1LE subpath and its F1 experiment. The older F1 cut run 46239736362 and composition attempt 46241054043 do not need to be repeated; no additional parent Cover should be counted from them.
- Current sibling D0=0RE is `1RB---1RC0LC1LB0RD0RE---------------`, directly under `raw17_0lc_0rd`. This is distinct from Agent9's accepted D1=0RE child under D0=0RD (`raw17_0lc_0rd_0rd_0re`; runs 46234018370/46235235431). It has 1,946 ordinary FAR and seven width-two BlockFAR search leaves in the saved recipes. Base/config/workflow support is added; the correct first query is E1 (slot 9) after six steps. Two source-acceptance attempts, 46246460565 and [46248723568](https://github.com/FlareZ123/bb6/actions/runs/46248723568), were terminated by runner shutdown during child-module compilation (no Lean diagnostic, no artifact). The second compiled all 1,946 FAR AutoLeaf theorems and reached Kid14. Retry [46250214838](https://github.com/FlareZ123/bb6/actions/runs/46250214838) uses 8-way closure parallelism. This remains unproven until the complete root Cover and axiom audit pass.
- No whole Raw17 parent Cover or Canonical38 decrement is established. The global Raw17 membership check still depends on a dependency-closed Canonical37 kernel artifact; do not run the membership workflow without it.

---

## Reusable proof path

This work extends the existing `im-results/agent1-multiparent-cut` driver and the existing `.github/workflows/agent46-raw13-cut.yml` `multiParentCut` target. No new workflow or duplicate search engine was created. The generated parent refinements and child Covers are checked by Lean 4.36.0-rc2 through the dependency-closure step. The accepted generated declarations report the standard axiom profile `[propext, Classical.choice, Quot.sound]`; the workflow's source audit rejects `sorryAx` and `native_decide`.

## Raw17

Parent table: `1RB---1RC---1LB---------------------` (A0=1RB, B0=1RC, C0=1LB). Cut 3, 9 holes, first query B1 at step 3.

| Run | Depth / limit | Frontier count | Weighted frontier mass | Closed first-level children |
|---|---:|---:|---:|---:|
| [46228793699](https://github.com/FlareZ123/bb6/actions/runs/46228793699) | 2 / 500 | 224 | 3,076,171,875,000 | 3 / 16 |
| [46229109055](https://github.com/FlareZ123/bb6/actions/runs/46229109055) | 3 / 1,000 | 2,502 | 2,180,175,781,250 | 3 / 16 |

Depth-2 closed children: B1 moves `0LB`, `0RB`, and `1RB` (generated child indices 01, 07, 19). At depth 3 these remain the only fully closed first-level children. The deeper search has 97 cycle leaves and 142 split nodes, with 2,502 unresolved leaves; it closes more weighted mass but does not yet close another complete first-level child.

Depth-3 open-child residual counts:

| B1 move | Residual count | Unweighted branch open mass |
|---|---:|---:|
| `0LA` | 208 | 117,187,500,000 |
| `0RA` | 144 | 93,750,000,000 |
| `1LA` | 176 | 105,468,750,000 |
| `1RA` | 128 | 87,890,625,000 |
| `1LB` | 145 | 99,853,515,625 |
| `0LC` | **81** | 76,416,015,625 |
| `0RC` | 96 | 76,171,875,000 |
| `1LC` | 128 | 87,890,625,000 |
| `1RC` | 112 | 82,031,250,000 |
| `0LD` | 336 | 117,187,500,000 |
| `0RD` | 276 | 99,609,375,000 |
| `1LD` | 376 | 128,906,250,000 |
| `1RD` | 296 | 105,468,750,000 |

The four D-target branches have fresh-state multiplicity 3; the table shows the unweighted branch mass, while the root frontier mass includes that multiplicity. The lowest residual-count branch is B1=`0LC`; it is isolated as a separate parent below.

## Raw133

Parent table: `1RB---1RC---0RD---1LE---------------` (A0=1RB, B0=1RC, C0=0RD, D0=1LE). Cut 5, 8 holes, first query E0 at step 4.

[Depth-2 run 46228796517](https://github.com/FlareZ123/bb6/actions/runs/46228796517) succeeded at source checking but produced no closed first-level child: 576 unresolved leaves, weighted frontier mass 140,625,000,000, 25 split nodes, and zero cycle/state/last/bounded leaves. Each of its 24 first-level children has 24 residuals and unweighted open mass 5,859,375,000. This pilot is not worth deepening without a new certificate source.

## Targeted Raw17 child

B1=`0LC` gives the partial table `1RB---1RC0LC1LB---------------------`, cut 3, 8 holes, and next first query C1 at step 4. This is the smallest depth-3 residual-count child (81 leaves). It is configured as `raw17_0lc` in `parents.json`, with a separate `Raw17_0LcBase.lean` and the existing `multiParentCut` workflow target.

- Targeted run **46229598077** succeeded with depth 3 and scanner limit 1,000: 1,126 unresolved leaves, weighted frontier mass 55,351,562,500, 37 cycle leaves, and 58 split nodes.
- It closes **11/16** C1 children. The five open children are `0RB` (1 residual), `0LD` (316), `0RD` (217), `1LD` (316), and `1RD` (276).
- The lone `0RB` residual is exactly `1RB---1RC0LC1LB0RB------------------`. Its known transitions enter the closed B/C subsystem (B0=1RC, B1=0LC, C0=1LB, C1=0RB) after the initial A0=1RB step. I added a targeted BlockFAR certificate for this partial table, plus a source consumer and the Agent13 BlockFAR import override.
- FAR-backed run **46230907785** succeeded; artifact **15297922024**. The exact residual `1RB---1RC0LC1LB0RB------------------` was closed by one BlockFAR bounded leaf. The source consumer and proof closure compiled successfully.
- The B1=`0LC` parent now has **12/16** C1 children covered: every move to existing states A/B/C is closed. Only the four fresh-state D branches remain open: `0LD` (316 residuals), `0RD` (217), `1LD` (316), `1RD` (276). The updated summary reports 1,125 unresolved leaves, weighted frontier mass 49,248,046,875, 37 cycle leaves, 58 split nodes, and one bounded leaf. `parent_cover_emitted=false` because those four D branches remain.
- Next target: isolate C1=`0RD` (217 residuals), the smallest of the four fresh-state branches.

The local Covers here do not yet prove Raw17 or Raw133 is eliminated from the Canonical38 global roster. A complete parent Cover and the separate global membership/consumer proof remain required.



## Raw17 B1=0LC, C1=0RD subparent

The smallest open fresh-state D branch of the Raw17_0Lc parent was C1=`0RD` (217 residuals), so it was isolated as parent `raw17_0lc_0rd`:
- Table: `1RB---1RC0LC1LB0RD------------------`
- Cut 4, 7 holes, first query D0 at step 5.
- Depth-3 run **46231226604** succeeded: 2,155 unresolved leaves, weighted frontier mass 1,904,687,500, 132 cycle leaves, and 102 split nodes.
- **9/20** D0 children closed. The 11 open children are `0RA` (116), `1RA` (157), `1LB` (96), `1LC` (136), `1RC` (1), `0RD` (96), `1RD` (136), `0LE` (217), `0RE` (384), `1LE` (360), and `1RE` (456) residuals.
- The one-residual child D0=`1RC` is table `1RB---1RC0LC1LB0RD1RC---------------`. A 200,000-step exploratory simulation observed D0 49,823 times and never observed D1; this is only a heuristic observation, not a proof. A targeted BlockFAR certificate/source consumer has been added for this exact table.
- First FAR run **46231405392** failed before Lean because the target table string had length 39 rather than 36. The table string was corrected to the exact 36-character encoding. Corrected run **46231468944** succeeded (artifact **15297319981**): the D0=`1RC` child was closed by one BlockFAR bounded leaf. The subparent now has **10/20** D0 children covered, 2,154 unresolved leaves, weighted frontier mass 1,660,546,875, 132 cycle leaves, 102 split nodes, and one bounded leaf. Remaining open children are `0RA` (116), `1RA` (157), `1LB` (96), `1LC` (136), `0RD` (96), `1RD` (136), `0LE` (217), `0RE` (384), `1LE` (360), and `1RE` (456).

No complete parent Cover is claimed for this subparent; the remaining 11 D0 branches are open.


## Raw17 B1=0LC, C1=0RD, D0=0RD subparent

The smallest open D0 children in `raw17_0lc_0rd` were `1LB` and `0RD`, each with 96 residuals. The latter is isolated as `raw17_0lc_0rd_0rd`:
- Table: `1RB---1RC0LC1LB0RD0RD---------------`
- Cut 4, 6 holes, first query D1 at step 6.
- Depth 3, scanner limit 1,000.
- Base: `Raw17_0Lc_0Rd_0RdBase.lean`.
- CI run **46232234776** succeeded (artifact **15299080060**): 624 unresolved leaves, weighted frontier mass 19,500,000, 86 cycle leaves, 31 split nodes, and zero bounded leaves. It closes **16/20** D1 children: every move to existing states A-D is covered. Only four fresh-state E children remain open: `0LE` (96 residuals), `0RE` (96), `1LE` (216), and `1RE` (216). The next target is `0LE`, one of the two smallest branches.

This is an intermediate targeted search, not a complete Cover.


## Raw17 B1=0LC, C1=0RD, D0=0RD, D1=0LE subparent

The smallest fresh-state E branches of `raw17_0lc_0rd_0rd` were D1=`0LE` and `0RE`, each with 96 residuals. D1=`0LE` is isolated as `raw17_0lc_0rd_0rd_0le`:
- Table: `1RB---1RC0LC1LB0RD0RD0LE------------`
- Cut 5, 5 holes, first query E0 at step 7.
- Depth 3, scanner limit 1,000.
- Base: `Raw17_0Lc_0Rd_0Rd_0LeBase.lean`.
- CI run **46232721177** succeeded (artifact **15298657084**): 432 unresolved leaves, weighted frontier mass 270,000, 98 cycle leaves, and 23 split nodes. It closes **20/24** E0 children: all moves to existing states A-E are covered. The only open children introduce F: `0LF` (48 residuals), `0RF` (24), `1LF` (216), and `1RF` (144).
- The smallest branch D1=`0LE`, E0=`0RF` is isolated as `raw17_0lc_0rd_0rd_0le_0rf`: table `1RB---1RC0LC1LB0RD0RD0LE0RF---------`, cut 6, 4 holes, first query F0 at step 8, depth 3, limit 1,000. Base `Raw17_0Lc_0Rd_0Rd_0Le_0RfBase.lean`; CI run **46233013464** is queued.

This is another intermediate targeted search, not a complete Cover.


## Raw17 B1=0LC, C1=0RD, D0=0RD, D1=0LE, E0=0RF, F0=1LE descendant

The outer `raw17_0lc_0rd_0rd_0le_0rf` parent is split at F0. The only open F0 child is `1LE`; its child is isolated as `raw17_0lc_0rd_0rd_0le_0rf_1le`:

- Inner table: `1RB---1RC0LC1LB0RD0RD0LE0RF---1LE---`.
- Correct first query: F1 (slot 11, `(5,true)`) after 10 steps. The trace is `A0,B0,C0,B1,C1,D0,D1,E0,F0,E0`; E0 (slot 8) is already assigned to `0RF`.
- Inner cut run **46239736362** succeeded at source checking and produced artifact **15301557833**. This establishes the configured cut tree compiles, but does not establish an empty frontier or a `parent_cover` theorem.
- Composition/diagnostic workflow **46241054043** is queued. It installs Lean via elan, runs `block_pattern_probe.py`, downloads the outer/inner artifacts, prints the inner `run.json` and `.open` residuals, and compiles `ResidualExtension.lean` plus `Raw17_...Compose.lean` if the inner root has `parent_cover`.
- The earlier composition run `46240348381` failed because an invalid Docker image name was used; the workflow now installs Lean through elan. My duplicate queued inner run `46239738526` was cancelled after the successful artifact above appeared.

### Exploratory F1 pattern results

`block_pattern_probe.py` adapts the Appendix-D tape compression from `resources/2026-11-07-deepmind-autonomous-bb6-discovery.md`. A JavaScript prototype sampled 11 F1 assignments for 1,200 steps and found simple one-counter drift patterns. The most structured candidate is F1=`1LC`: macro phases `A(k)=1 0 [D>] 1^k` (odd k), `B(k)=1 0 0 [D>] 1^k` and `C(k)=1 1 0 [D>] 1^k` (even k), with candidate 11/8/17-step transitions and net `A(k)→A(k+2)` in 36 steps. Exact base traces and tape snapshots are in `block-pattern-probe-notes.md`. These are simulation conjectures, not formal results.

Do not claim a complete parent Cover or Canonical38 decrement until the queued composition workflow succeeds and the separate global membership/consumer proof is established.