# Raw133 E0=0LA — H272-containing nested Covers

**Strongest accepted theorem:** `BB6.Agent30Raw133Join4.four_hole_cover : Cover (WeightedBound (2^280)) BB6.Agent30Raw133A4.parent`. [Source run 47052190547](https://github.com/FlareZ123/bb6/actions/runs/47052190547) succeeded at revision `f04cf67e0181ab021316fa0a3cb9543f10eb52ed`, using the actual accepted three-hole Cover and four-hole residual refinement, both with exact closure identities and standard axioms only. Artifact `h272-raw133-joined4` (15692962844, SHA256 `5cebb8ea67c97218244a75c4040c3a858aac9696dce4e2a473733751870d5cfb`) expires 2026-12-17T06:43:56Z. The exact cylinder contains 390,625 labelled completions. It is not the whole Raw133 parent and does not change Canonical37.

## Source-accepted chain

| Cylinder literal (36 characters, --- = hole) | Holes | Weighted Cover |
|---|---:|---|
| `1RB0LF1RC1RA0RD0RB1LE---0LA1LE1RD1LA` | 1 | [H272 source rank cut](../../results/2026-12-02-h272-two-sided-rank-cut-agent30.md), run 46978723143 |
| `1RB0LF1RC1RA0RD0RB1LE---0LA------1LA` | 3 | `BB6.Agent30Raw133Join.three_hole_cover`, [run 46982043447](https://github.com/FlareZ123/bb6/actions/runs/46982043447), artifact 15661076683 |
| `1RB0LF1RC1RA0RD---1LE---0LA------1LA` | 4 | `BB6.Agent30Raw133Join4.four_hole_cover`, run 47052190547 |

The three-hole finite checker had one exact H272 residual (25 completions). The four-hole first-hole tree queries C1 after 11 primitive transitions; its exact conditional frontier consists of the three-hole table alone (15,625 completions). The four-hole bank has 156 splits, 1,801 cycle leaves, 809 last-hole leaves, 978 FAR candidates, and one residual; the conditional reduction passed [46981386407](https://github.com/FlareZ123/bb6/actions/runs/46981386407). The checked equality `Raw133A4.targetTable = Raw133Neighbor.parent` connects the actual receiving table to the source accepted Cover. All 390,625 completions are covered; neither H272's exact clock nor authentic halting is needed for maximality.

## Next receiving boundary

The five-hole table `1RB0LF1RC---0RD---1LE---0LA------1LA` queries B1 at step 8. B1=1RA (move 18) is exactly the accepted four-hole table. The other 23 move branches have deterministic first-hole cut/FAR recipes under `ancestor5-recipes/`, at intermediate bound 1,000,000. The community 1,094-literal roster contains only H272 in this cylinder; that is a routing hint, not a proof. The first accepted sibling is B1=0LA (move 00), source run [47053443654](https://github.com/FlareZ123/bb6/actions/runs/47053443654). The old nine-child batch [47054239275](https://github.com/FlareZ123/bb6/actions/runs/47054239275) was interrupted by runner shutdown (exit 143), not by a reported Lean diagnostic; individual branches should be checked instead of replaying the same long batch.

### Modular stack abstraction closes two candidate sibling cuts

Use a push abstraction combining the nearest (k) bits with a statistic modulo (m): the number of ones, the integer value of the stack, or occurrences of a nonzero adjacent-bit pattern. Leading blank zeros preserve the initial abstract state. The ordinary two-sided FAR learner constructs the finite push/predecessor graph and its reachable abstract configurations. Its output is untrusted until the existing Lean checker accepts it. This supplies six new candidate infinite nonhalting certificates (not finite simulation bounds):

| Exact partial table | Statistic | (k,m) | Abstract configurations |
|---|---|---|---:|
| `1RB0LF1RC1LA0RD0RE1LE0RB0LA---0LA1LA` | adjacent 11 pairs | 7, 2 | 452 |
| `1RB0LF1RC1LA0RD0LD1LE0RA0LA---0LC1LA` | stack value | 8, 5 | 277 |
| `1RB0LF1RC1LA0RD1RC1LE1RE0LA---0RC1LA` | ones count | 6, 4 | 196 |
| `1RB0LF1RC1LA0RD0RC1LE0LD0LA---1LD1LA` | ones count | 7, 4 | 188 |
| `1RB0LF1RC1LA0RD1RC1LE0RD0LA---1LD1LA` | ones count | 6, 4 | 128 |
| `1RB0LF1RC1LB0RD1RE1LE---0LA1RF0RA1LA` | ones count | 4, 6 | 283 |

The first five replace every formerly unresolved leaf of move 12 (B1=1LA); the last replaces the sole unresolved leaf of move 13 (B1=1LB). Deterministic recipe replay regenerated both empty-residual branch wrappers: move 12 has 191 splits, 2,836 cycle leaves, 1,112 last-hole leaves and 446 FAR certificates; move 13 has 211 splits, 3,241 cycle leaves, 1,305 last-hole leaves and 308 FAR certificates. Each branch represents 390,625 labelled completions. These are **discovery-complete candidate Covers**. The compact [six-leaf bank](Raw133A30ModularLeaves.lean) is source-accepted in [run 47109658223](https://github.com/FlareZ123/bb6/actions/runs/47109658223) at `b948a7f65c4d430e22ca93d6c096f4e03aa9df79`: `BB6.Agent30Raw133ModularLeaves.all_safe` checks all six simultaneously, with standard axioms only. Evidence artifact 15721905791; compiled closure 15721685968. The actual receiving targets [move 12](Raw133A30A5Branch12.lean) and [move 13](Raw133A30A5Branch13.lean) have separate manual source checks queued. A compiled individual leaf bank alone does not accept a full branch. The remaining five-hole parent still needs every sibling and the exact parent join.

### Additional sibling refinement

The same exact modular learner and deterministic recipe replay discharged 134 additional residuals across the following siblings. This is a discovery-complete candidate frontier where the last column is zero, not a source acceptance. Exact literals, statistic descriptors and abstract-state counts are in [modular-refinement-14-23.json](modular-refinement-14-23.json); each receiving wrapper and replay recipe was regenerated.

| B1 move index | Before | Discharged | Remaining |
|---:|---:|---:|---:|
| 14 | 7 | 7 | 0 |
| 15 | 10 | 10 | 0 |
| 16 | 7 | 7 | 0 |
| 19 | 60 | 60 | 0 |
| 21 | 54 | 46 | 8 |
| 23 | 7 | 7 | 0 |

Move 23 uses the larger odd modulus 15 for its final stack-value leaf. Moves 16, 19 and 23 have empty candidate frontiers. Move 21 retains exact residuals; moves 14 and 15 are closed by the stronger product abstraction described below. Do not equate any of these local discoveries with a global parent decrement.

The five leftmost right-going zero-write siblings (moves 7–11) have a further 93 candidate residual eliminations. See [exact modular-refinement-07-11.json](modular-refinement-07-11.json).

| B1 move index | Before | Discharged | Remaining |
|---:|---:|---:|---:|
| 7 | 8 | 1 | 7 |
| 8 | 10 | 2 | 8 |
| 9 | 28 | 17 | 11 |
| 10 | 68 | 60 | 8 |
| 11 | 16 | 13 | 3 |

### Product of run abstraction and modular statistic

A plain modular gram cannot distinguish the final three residuals of moves 14 and 15, and neither can the prior run/block-run abstractions alone. Their product **does** close the exact candidate cuts. The length statistic counts represented cells after the first nonblank bit (a flag keeps padding zeros invisible); the 01 count tracks run boundaries modulo two. For move 14 the product of one-run saturated abstraction with length parity yields 98 abstract configurations. For move 15 the two final leaves use RLE(4,3,4) and RLE(3,3,4) with boundary parity, respectively 1,055 and 622 configurations. The [exact three-leaf manifest](modular-stack-refinement-14-15.json) and deterministic replay recipes preserve all witnesses. Both move 14 and move 15 now have empty candidate frontiers, pending exact source checks. The preceding table includes these three additional eliminations.

Local shell and Python execution returned ClientError before execution in this invocation. The exact JS learner/replay was run through the available runtime; Lean checking uses the existing manual shared source-closure workflow. No new workflow is needed.

## Reproduction

The exact three-hole source is checked in. The four-hole tree and FAR bank are in `ancestor4-tree.json` and `ancestor4-far.json`; `node emit_ancestor.cjs 4` regenerates the source, rejecting a root mismatch. The shared manual closure workflow checks `Raw133A30Ancestor4.lean`. The existing manual `h272-rank-cut.yml` mode `integrate4` consumes the authenticated prior closures and verifies `Raw133A30Bounded4.lean`, including the exact equality and transitive axiom profiles. No automatic per-commit workflow is introduced.

For the five-hole siblings, `node ancestor5.cjs 12 generated-ancestor5-12 ancestor5-recipes/12.json` (analogously 13) reconstructs the exact generated modules, including the modular statistics; the shared manual closure workflow compares the regenerated root wrapper against the committed source. The modular leaf bank is independently reconstructible from the six listed recipes and `emit_ancestor.cjs`.
