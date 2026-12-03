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

The five-hole table `1RB0LF1RC---0RD---1LE---0LA------1LA` queries B1 at step 8. Its B1=1RA child is exactly the accepted four-hole table. The other children still require a complete checked cut or other typed Cover. The current community 1,094-literal roster contains only H272 in this five-hole cylinder. This is a routing hint, not a proof of the remaining children. Use the existing checked finite-cut and FAR machinery; do not replay H272. The initial 1,000-step scan has several thousand open cylinders; a single late first-hole arrival at step 4,188 shows that an invariant bound of 1,000 for this wider parent is too low. Raise the intermediate checker bound (not the final 2^280) for actual late first-hole paths.

## Reproduction

The exact three-hole source is checked in. The four-hole tree and FAR bank are in `ancestor4-tree.json` and `ancestor4-far.json`; `node emit_ancestor.cjs 4` regenerates the source, rejecting a root mismatch. The shared manual closure workflow checks `Raw133A30Ancestor4.lean`. The existing manual `h272-rank-cut.yml` mode `integrate4` consumes the authenticated prior closures and verifies `Raw133A30Bounded4.lean`, including the exact equality and transitive axiom profiles. No automatic per-commit workflow is introduced.
