# External Lean work on BB(6) holdout #696

**Classification:** external research resource and candidate technique source, not a BB(6) result and not a Canonical35 reduction.

## Machine crosswalk

The machine studied by Xiang Qiu is

```
1RB1LB_1LC0RD_0LE1LA_0RF1RA_1LE0LA_---0RB
```

The same literal occurs at line 2 of `resources/11-29-2026-BB6_holdouts_515.txt`, as H002 (representative index 2, one literal) in `im-results/agent19-hard-root-crosswalk/community-input-index.json`, as family F058 in `im-results/holdout-family-coverage/2026-10-16-rooted-ledger.csv`, and as the identity group2 entry in `im-results/agent20-roster-merge/PrimitiveForestPart01.lean`. The older rooted ledger explicitly says this entry is not curated there. More decisively, it is **not compatible with the current Canonical35 root**: `im-results/agent50-weighted-tnf-pilot/TNFPilot.lean` fixes the time-2 slot `(state C, read 0)` to `0RD` (write 0, move right, next state D/index 3), whereas the holdout table's C0 entry is `0LE` (write 0, move left, next state E/index 4). Every Canonical35 roster member refines this root path, so this machine is not one of the 35 residual entries. The external results therefore do not directly advance the current Raw49/Raw46 chain; they remain relevant to the broader holdout/primitive-forest research.

## External papers and source

- [The BB(6) Holdout #696: Machine-Checked Right-Boundary Safety, Global Progress, and Obstructions to Local Certificates](https://projectdiderot.com/papers/e5fb9868-07dc-4812-a85e-e4446a493a7d), Xiang Qiu, submitted 30 November 2026.
- [BB(6) Holdout #696 as an Exact Integer Gap Iteration](https://projectdiderot.com/papers/5177d727-a9a5-4098-bcee-045e3302e8ca), Xiang Qiu, submitted 3 December 2026.
- [An Anchored Left-Window Reduction and Two Locality Obstructions for BB(6) Holdout #696](https://projectdiderot.com/papers/8c176c80-9aa0-44ba-a656-009827765810), Xiang Qiu, submitted 3 December 2026.
- [Lean source and finite replay data](https://github.com/spacexun2/bb6-holdout-696); the first paper records release [v1.3](https://github.com/spacexun2/bb6-holdout-696/releases/tag/v1.3). The formalization reports Lean 4.34.0; recompile against this repository's pinned Lean 4.36.0-rc2 before importing any theorem.

## Proved statements reported by the papers

1. From step 2,594,120 onward, the head is not in state F at the position 99 cells left of the current right record; any halt is at least 106 cells left of that record.
2. For every prescribed right cut, the blank-tape run either halts or reaches that cut. This is a global-progress alternative, not a nonhalting theorem.
3. An executable integer-gap iteration is proved equivalent to the original blank-tape run, preserving completed instruction count, fatal cell and historical right record.
4. Any blank-tape halt must be preceded by a protected singleton deletion; the cut supplying the singleton of the first such deletion has a restricted exterior history. The papers leave ruling out that history on the blank orbit open.
5. The anchored left-window work proves a single-residue collar implication and excludes one particular labelled history at a later contact. Synthetic configurations used to show limitations of local projections have no established reachability from the blank tape.

## Relevance and limits

The gap iteration is a promising independent simulator/coordinate system, and the protected-singleton necessity is a concrete filter for future local obstruction searches. The right-boundary progress theorem can rule out bounded-run arguments that ignore the possibility of arbitrarily long rightward progress. None of these results decides whether this machine halts. They therefore do not yet provide a `Cover` at the BB(6) champion score and must not be counted as a global roster reduction.

The immediate follow-up is to decide whether the gap-iteration and protected-singleton techniques can be generalized to other members of the primitive forest. Do not spend further effort checking Canonical35 membership for this literal: the explicit C0 next-state mismatch already excludes it from that root.
