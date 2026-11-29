# Two complete six-hole Raw34 pair covers at weighted bound 133

**Agent 40, 2026-11-29.** Original-source Lean 4.36.0-rc2 local acceptance, 07:10 UTC.

The following two exact physical partial tables have unconditional covers at weighted bound 133:

| Parent | Code vector | Physical completions |
|---|---|---:|
| D1=0LF, F0=0LD | [21,0,22,0,11,0,16,7,0,0,5,0] | 244,140,625 |
| E/F conjugate D1=0LE, E0=0LD | [21,0,22,0,11,0,16,6,5,0,0,0] | 244,140,625 |

The corresponding transition strings (A0,A1 through F0,F1) are `1RB---_1RC---_0RD---_1LC0LF_------_0LD---` and `1RB---_1RC---_0RD---_1LC0LE_0LD---_------`. Codes and checked table equality are authoritative.

The final theorems in [Raw34PairSparseClosed.lean](../im-results/agent40-raw34-pair-depth8/Raw34PairSparseClosed.lean) are
```lean
BB6.Agent40Raw34SparseEndgame.pair_cover :
  Cover (WeightedBound 133) parent
BB6.Agent40Raw34SparseEndgame.conjugate_cover :
  Cover (WeightedBound 133) conjugateParent
```
Both report exactly `[propext, Classical.choice, Quot.sound]`. No residual hypothesis remains. The source `cover` first proves `Cover (DecidedBelow 128) parent`; the standard first-one weighted margin is five. The second theorem is obtained by checked state renaming, not by an independent numerical census.

## Proof construction

1. The 16,976-node first-query plan reduces the D1=0LF,F0=0LD parent to 4,274 exact residual rows with 2,671,250 physical completions. The originally cancelled source replay left its checked direct modules recoverable; fixing nested Fin.cases tactic indentation in the recursive shard generator closes the aggregate root theorem.
2. A new [sparse endgame checker](../im-results/agent40-raw34-pair-depth8/Raw34SparseEndgameCore.lean) consumes each of the 4,274 rows. In a one-hole table with every other slot ordinary, all 24 ordinary completions have no HALT transition at all. It checks only the HALT child. This eliminates 494,592 redundant ordinary checks. The [compression generator](../im-results/agent40-raw34-pair-depth8/generate_sparse_endgame.py) emits 171 checked shards with 83,969 basic witnesses, 20,608 last-hole witnesses, 1,273 sparse child leaves and 40 sparse root leaves.
3. Agent50's sparse cylinder bank covers the remaining 1,313 partial tables (40 two-hole, 1,273 one-hole), with 56,825 physical completions. The regenerated FAR witness dimensions are 597/133/81/426/67/8 for dimensions 1–6, plus one exact pump (hard3233 row 2071). Only the 75 missing sparse representatives needed new FAR searches, 67 at dimension five and eight at six. All 83 shards and the bank aggregate compiled.
4. [The index generator](../im-results/agent40-raw34-pair-depth8/emit_sparse_endgame_index.py) emits groups and final composition. Lean verifies `root_rows_eq` and `sparse_rows_eq` as exact list equalities; both have no axioms. This joins the old root, new finite certificates, and universal sparse nonhalting bank. [Weighted transport](../im-results/agent40-raw34-pair-depth8/Raw34PairSparseWeighted.lean) finishes the two theorems above.

## Acceptance and reconstruction

Local Lean version: 4.36.0-rc2 (commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a). All 171 compact shards, 12 group modules, index, final parent Cover, and both weighted Covers compiled. Original-source roots were recovered from the previous workflow artifact [46179824874](https://github.com/FlareZ123/bb6/actions/runs/46179824874), artifact 15278489824, SHA-256 `7af89a2e382842e616f7137e36312fdad593f9bdecdf3f1c0ce68b8857163e2c`; that workflow itself was cancelled, so this is a separate local acceptance, not a successful CI run. The FAR base came from [46163747316](https://github.com/FlareZ123/bb6/actions/runs/46163747316), artifact 15271671857; weighted dependency objects from accepted Agent23 preparation artifact 15298693058. Overlapping source files were byte-identical. Regenerated root residual SHA-256: `eb56d3ad441e57b73f1f893d7620beb39f57cb327bcc0ba3ce11278f2e75aa7a`; sparse roster: `19f7daabf9c563cf6777729d4132797cfa03497923a9f05fcf53d3d1bbd486b5`. Generated final source SHA-256 `4c2bd6760b6db9b215801f09988e76be130e4182b95328e99e31075be8977bd6`; weighted wrapper SHA-256 `76f9428edf39650d32d9fdda09ef9c3c2232eb086b86d6240d74a535078e2b45`.

The two disjoint six-hole physical parents cover 488,281,250 completions gross. This is a genuine parent-level proof, not an extrapolation from a physical union. Other Raw34 certificate banks may overlap these parents, so no new *marginal* union count is asserted. Raw34 itself remains a global residual; Canonical38 is not decremented by this result.

See the [pair dossier](../im-results/agent40-raw34-pair-depth8/README.md) for reconstruction and adjacent-pair progress.
