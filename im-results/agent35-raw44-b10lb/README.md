# Raw44 B1=0LB: scanner and counter proof frontier

## Scope and current status

This dossier concerns the B1=0LB child of the Raw44 partial-machine parent. The frozen hard-leaf roster contains 723 entries (SHA-256 `c8db419a227c2d472a303998c440187d39b95d6a8585467956b7db19365aee41`). The existing replay in `replay.cjs` covered 687/723 before the scanner additions below.

Nine additional leaves now have source-accepted universal nonhalting proofs:

| Leaves | Method / source | Source-audit evidence |
|---|---|---|
| 234, 271, 612, 619 | Agent16 finite scanner certificates | Workflow run [46297864838](https://github.com/FlareZ123/bb6/actions/runs/46297864838) |
| 155, 214 | Agent16 finite scanner certificates | Workflow run [46302364267](https://github.com/FlareZ123/bb6/actions/runs/46302364267) |
| 215, 217, 218 | Agent38 token-counter family | Source-audit run [46300781577](https://github.com/FlareZ123/bb6/actions/runs/46300781577), 35 theorem declarations |

The six Agent16 scanner source modules are now durable in `im-results/agent16-raw44/`:

- [Raw44Scan155.lean](../agent16-raw44/Raw44Scan155.lean)
- [Raw44Scan214.lean](../agent16-raw44/Raw44Scan214.lean)
- [Raw44Scan234.lean](../agent16-raw44/Raw44Scan234.lean)
- [Raw44Scan271.lean](../agent16-raw44/Raw44Scan271.lean)
- [Raw44Scan612.lean](../agent16-raw44/Raw44Scan612.lean)
- [Raw44Scan619.lean](../agent16-raw44/Raw44Scan619.lean)

They were exported from successful, pinned Lean 4.36.0-rc2 jobs and committed together in [a725fd216e](https://github.com/FlareZ123/bb6/commit/a725fd216e). The Agent16 scanner registry now records all six; source-export run 46304520324 is preserved there. The explicit transitive axiom allowlist is `{propext, Classical.choice, Quot.sound}`. The source dependencies `ScanInvariant.lean` and `ScanRules.lean` are in this directory. Agent38's token-counter source is `im-results/agent38-raw43-pair/Raw44B10LBTokenCounter.lean`.

**Important distinction:** these are accepted individual leaf theorems, not a completed B1=0LB parent Cover. The nine leaves are now staged in `accepted_external` in `b1-0LB-frontier-witnesses.json`, and `replay.cjs` consumes that field. The exact 723-leaf replay has not yet been rerun, so 696/723 remains an expected count, not a verified current replay. No Raw44 top-level or Canonical37 decrement is claimed.

A separate bounded-debt proof for leaf 670 passed the original-source audit in run [46299999596](https://github.com/FlareZ123/bb6/actions/runs/46299999596). Its generated `Raw44Debt670.lean` source is being exported through the same opt-in workflow; do not count it in the parent until the source module is committed and replayed.

## Remaining hard leaves

After the nine scanner acceptances, the previously recorded residual list is:

`73, 76, 163, 194, 302, 304, 346, 500, 589, 590, 594, 601, 604, 631, 638, 647, 653, 659, 665, 670, 678, 679, 680, 682, 683, 712, 716`.

Leaf 670 has the separate bounded-debt result noted above. Agent38 is investigating 73/76/163/194 with a non-affine token/carry approach. Agent16 has been investigating the late repeated-prefix family including 653/659/665/712/716. Coordinate before taking those cases.

## Scanner proof method and reproducibility

- `scan_discover.py` searches for finite local scan/return rules and a finite DFA over scanner suffixes. Discovery is untrusted; it does not itself establish nonhalting.
- `ScanInvariant.lean` and `ScanRules.lean` define the generic Lean semantics and kernel-checked invariant interface.
- `im-results/agent16-raw44/generate_scanner_proofs.py` generates the leaf-specific Lean module. The generated source proves each local rule, product edge, blank entry, and positive-cost return.
- `.github/workflows/agent16-raw44-scanners.yml` is still manual-only. Its default path is unchanged. The optional `commit_sources` input exports generated `Raw44*.lean` modules after successful jobs; the optional `deep_search` inputs expose larger discovery bounds.
- `replay.cjs` and `prepare_frontier.py` rebuild the exact hard-leaf witness bank and parent candidate. They remain the necessary integration gate.

Default scanner discovery has failed for 73, 76, 163, 194, 302, 304, 679 and 680, with `No inductive scanner candidate found`. These failures only reject the current bounded-depth scanner heuristic; they are not halting decisions. Do not repeat the same default scan on those tables.

## A1-variant family: 678, 679, 680, 682, 683

These five exact tables share every transition except A1:

| Leaf | Exact table |
|---:|---|
| 678 | `1RB0LE_1RC0LB_0RD1RE_1LD1LB_0RF1RC_1RA---` |
| 679 | `1RB0RD_1RC0LB_0RD1RE_1LD1LB_0RF1RC_1RA---` |
| 680 | `1RB1LC_1RC0LB_0RD1RE_1LD1LB_0RF1RC_1RA---` |
| 682 | `1RB1RA_1RC0LB_0RD1RE_1LD1LB_0RF1RC_1RA---` |
| 683 | `1RB1RC_1RC0LB_0RD1RE_1LD1LB_0RF1RC_1RA---` |

The reproducible sparse-tape experiment is `frontier_sim.py`. At 1,000,000 steps per table, all five runs continued without halting or reading the undefined F1 transition; each read A1 at step 69. The head's leftmost visited position reached -1837 or -1841 while the rightmost stayed between 41 and 45. At every new left minimum the machine was in state B.

The first 63-step configuration is identical across the five variants: state B, head/minimum -5, tape word `011100111011111`. After the A1 branch, 678/679/680/683 reach the same frontier configuration at steps 118/116/116/114 respectively: state B at the new minimum, tape word `0000011100000000111111`. Variant 682 reaches a different phase at step 186, with tape word `00000111000000000000111111`.

For 678, the new-minimum intervals begin `27,5,19,5,55,5,29,5,51,5,29,5,75,5,29,5,...`; the frontier words contain recurring zero/one blocks. These are finite computational observations only. They suggest a phase-sensitive token/counter invariant, but no inductive proof has been established. The default scanner failed for 679; a deeper parameterized search is now available through the existing manual workflow. The next useful experiment is one bounded deep search on 679, followed by a different invariant if it also fails.

## What remains unproved

The B1=0LB parent is open. Individual nonhalting certificates, source-closure audits, exact hard-roster replay, and the parent Cover are separate proof obligations. Nothing in this dossier determines BB(6) or supplies its universal upper bound.
