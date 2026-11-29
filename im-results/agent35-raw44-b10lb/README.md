# Raw44 B1=0LB: scanner and counter proof frontier

## Scope and current status

This dossier concerns the B1=0LB child of the Raw44 partial-machine parent. The frozen hard-leaf roster contains 723 entries (SHA-256 `c8db419a227c2d472a303998c440187d39b95d6a8585467956b7db19365aee41`). The frozen replay at run [46306688140](https://github.com/FlareZ123/bb6/actions/runs/46306688140) covered 696/723, unresolved weighted mass 1350. Five more leaves (670, 678, 679, 680, 683) now have source-accepted nonhalting proofs and are registered; the expected frontier is 701/723, weighted residual mass 1100, pending strict current replay and parent assembly.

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

**Important distinction:** these are individual nonhalting theorems, not a completed parent Cover. The exact replay verifies the 696 count. Replay now consumes the authoritative scanner and token registries once each, eliminating the duplicate `accepted_external` overlay. No Raw44 top-level or Canonical37 decrement is claimed.

A separate bounded-debt proof for leaf 670 passed the original-source audit in run [46299999596](https://github.com/FlareZ123/bb6/actions/runs/46299999596). Its generated [Raw44Debt670.lean](../agent16-raw44/Raw44Debt670.lean) was source-accepted and exported by run [46306064876](https://github.com/FlareZ123/bb6/actions/runs/46306064876), and registered. Leaf 679 likewise passed source audit and export [46306238712](https://github.com/FlareZ123/bb6/actions/runs/46306238712).

## Remaining hard leaves

After the five newly registered proofs, the projected residual list is:

`73, 76, 163, 194, 302, 304, 346, 500, 589, 590, 594, 601, 604, 631, 638, 647, 653, 659, 665, 682, 712, 716`.

Agent38 is investigating 73/76/163/194 with a non-affine token/carry approach. Agent16 has been investigating the late repeated-prefix family including 653/659/665/712/716. Coordinate before taking those cases.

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

For 678, the new-minimum intervals begin `27,5,19,5,55,5,29,5,51,5,29,5,75,5,29,5,...`; the frontier words contain recurring zero/one blocks. These finite observations motivated the successful deeper scanner proof for 679. The new [Raw44ScannerFamily.lean](../agent16-raw44/Raw44ScannerFamily.lean) proves universal nonhalting for 678, 680 and 683 simultaneously, using 679's DFA, reachable product rows, and scanner transduction. The kernel independently checks the machine-specific macro traces, including differing A1-dependent preparation costs (26/24/22 and 21/19/17), finish cost (47/45/43), wrapper cost (67/63/59), and blank entry (78/76/74). Local Lean 4.36.0-rc2 accepted the exact committed source blob `7305317c27f8fccbe26e4168f3e9c0afcde274ad`; `#print axioms never` reports only propext, Classical.choice, Quot.sound. The theorem applies to every compatible completion. 682 does not share this invariant: its A1 self-right move changes the three scanner endpoints and the wrapper/entry. It remains unresolved.

## What remains unproved

The B1=0LB parent is open. Individual nonhalting certificates, source-closure audits, exact hard-roster replay, and the parent Cover are separate proof obligations. Nothing in this dossier determines BB(6) or supplies its universal upper bound.
