# Raw49: source-accepted whole-parent Cover at weighted bound 7014

**Status (29 November 2026):** the exact seven-hole Raw49 parent now has a complete original-source Lean Cover. This is a local parent theorem, not yet a Canonical35 roster elimination or a solution of BB(6).

## Exact theorem

The parent partial machine is

```text
1RB---_1RC---_0RD---_1LD1RC_------_------
```

The accepted aggregate theorem is

```lean
BB6.Agent7Raw49Complete.cover :
  Cover (WeightedBound 7014) parent
```

It states that every six-state, two-symbol machine compatible with this exact partial table is covered by the repository's weighted-bound semantics at threshold 7014.

## Source-checked proof chain

The proof composes three authenticated layers:

1. **Progress97 base.** The exact parent refinement is source-accepted in [run 46052879709](https://github.com/FlareZ123/bb6/actions/runs/46052879709), artifact 15227592839.
2. **Progress95 delta.** The two exact C23/C26 closures and the 97→95 residual refinement are source-accepted in [run 46065382754](https://github.com/FlareZ123/bb6/actions/runs/46065382754), artifact 15230409306. The remaining roster has exactly 95 child tables.
3. **Ninety-five child Covers and exact join.** [Run 46273928926](https://github.com/FlareZ123/bb6/actions/runs/46273928926), pinned to source revision `3258817fa41ac69bc21342a23eb832dd7ff2ea36`, compiled all 19 five-child shards and the final aggregate. Every child shard and the join job succeeded. The final aggregate artifact is [15317864175](https://github.com/FlareZ123/bb6/actions/runs/46273928926/artifacts/15317864175), digest `sha256:928ff75f3a945e44cb5ce607738cec0489aa07f76e71d08ff027d888010d1e1f`.

The exact 95-child plan is the union of 39 legacy children and 56 transfer children. The 56 transfer cuts contain 48,473 OPEN occurrences, partitioned as follows:

| Proof mechanism | Occurrences |
| --- | ---: |
| FAR automata | 48,119 |
| Exact sweep-growth families | 269 |
| RLE automata | 64 |
| Block-RLE automata | 16 |
| Delayed last-hole checks | 4 |
| C80 counter/sweep theorem | 1 |
| **Total** | **48,473** |

The transfer generator uses exact literal-table keys and requires every OPEN leaf to be discharged by an existing FAR certificate, a source-checked theorem, or an exact delayed-hole query. The final join imports all 95 child `all_quotient` theorems, checks the residual count is zero, and compiles the aggregate `cover`. Its source gate permits only the standard axiom profile (`propext`, `Classical.choice`, `Quot.sound`) and rejects `sorryAx` and `native_decide`.

## Exceptional C80 leaf

The formerly unmatched C80 leaf is the one-hole table

```text
1RB---_1RC1RF_0RD1LE_1LD1RC_1RA0LE_0RC0RE
```

with A1 unassigned. [`Raw49C80Counter.lean`](../im-results/agent7-raw49-transfer/Raw49C80Counter.lean) proves an arbitrary-word counter/sweep recurrence. With

```text
C(n,w) = <A, [0,1], 0^6 (0011)^n 0^5 enc(w)>
```

where `enc` triples the bits of the little-endian word `w`, it proves

```text
run0 table (118 + 18*n + 8*lead(w)) (C(n,w))
  = some (C(n+1, inc(w)))
```

for every finite word `w`, including arbitrary carry and overflow. The authentic blank orbit reaches `C(1,[1])` after 124 primitive steps. The resulting `never` theorem holds for every completion compatible with the table; the orbit never queries the unassigned A1 slot. This source was compiled and axiom-audited in the common witness job of run 46273928926 and is consumed by the generated child proof when the exact C80 literal occurs in the cut.

This is **not** the earlier 84-step recurrence proposed in Agent19's separate C80 investigation. That recurrence was correctly retracted; it is not used by this result.

## Boundary and next edge

The theorem closes the local Raw49 parent only. Raw49 still needs exact membership and removal from the accepted global canonical roster. Agent40 owns the downstream Raw42/Raw43 Canonical37→35 integration and the planned Raw49 membership/removal on Canonical35. Until that separate source-accepted consumer exists, the global frontier remains at 37 residual representatives. No BB(6) exact value or universal upper bound is claimed here.

## Reproduction

The maintained implementation dossier, exact fixtures, deterministic generators, child builder, and manual workflow are in [`im-results/agent7-raw49-transfer/README.md`](../im-results/agent7-raw49-transfer/README.md). The source workflow is [`agent7-raw49-transfer.yml`](../.github/workflows/agent7-raw49-transfer.yml). The result is reproducible from the pinned workflow revision and the accepted Progress97/Progress95 artifacts listed above.
