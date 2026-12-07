# Raw134 E0=0RF / F0=1LD: concentrated hard family and exact section equations

**Status:** all 40 difficult C1-hole discovery residuals have source-accepted weighted Covers at 210,002: 32 exact first-query halters (run [47357318405](https://github.com/FlareZ123/bb6/actions/runs/47357318405)), four RD growth leaves ([47499980614](https://github.com/FlareZ123/bb6/actions/runs/47499980614)), three RF growth leaves ([47363236506](https://github.com/FlareZ123/bb6/actions/runs/47363236506)), and distinct row 39 ([47364637359](https://github.com/FlareZ123/bb6/actions/runs/47364637359)). The full six-hole parent remains open until the exact receiving Cut passes. No global decrement is claimed.

Parent `1RB---1RC---0RD---1RE---0RF---1LD---`, six holes, 25^6=244140625 physical completions; first query E1 at step 7. Exact literal filter against the 1094-table 29 November community list found no literal extending this parent. This is an internal exhaustive-classification obligation, not an independent rediscovery of a known community machine.

## Shared counted section trace (4 December)

The 32 rows in `raw134_ld_late.py` all synchronize at the **same 13,200 section transitions** (including the terminal query arrival), starting at C0 after two ordinary steps. Every one reaches the same terminal tape and head (C1 at absolute head 26, 231 ones, support -302 through 35). The independent primitive simulation and the common macro replay agree exactly on every count. The latter records a constant cost adjustment per rule for every variant. The canonical row 7 has 6,450 Z sweeps, 97 B sweeps (all right prefix 11), 407 R11, 6,142 R101, 103 R1000 and one terminal 001001 gate, and 157,990 ordinary steps in total. The largest popped left-one run is 8. The 32 actual one-hole cylinders have combined mass 800. Each halt fill has the reported ordinary count plus one halt query; any ordinary fill makes the table total and hence nonhalting. A common conservative weighted bound is **210,002** (max ordinary count + 6), rather than the old discovery bound 20,000.

Reproduce with `python3 raw134_ld_late.py` (the `--open-steps` option is a separate finite experiment). Rows 4, 13, 24, 32 (D1=0RD) now have a [finite-witness all-parameter nonhalting proof](Raw134LdRDPump.md): exact shared growing-word recurrence, four positive-time affine clocks, and an independent Python checker of the primitive local rewrites and universal word identities. The original-source Lean closure passed run 47499980614 (`Raw134RDPumpCovers.lean`); receiving consumption is still required. Rows 37, 38, 40 have a source-accepted recursive seven-zero-carry proof (`Raw134LdRFCovers.lean`); the distinct row 39 uses alternating exceptional carry families (`Raw134LdRF39Cover.lean`). The earlier [packet-language proof](Raw134LdRFPacket.md) is a historical complementary derivation. The source proof now uses `Raw134LdLateCore.lean`, `Raw134LdLateTrace.lean`, and `Raw134LdLateCovers.lean`. Each `LeafN.cover` is a `Cover (WeightedBound 210002) LeafN.p` for the literal row N. The chain uses 132 blocks of at most 100 checked macro returns, with exact cost tuple `(92900,97,6450,6652)` before the final gate; actual count is `92908+97*b+6450*z+6653*f`. The 32 Covers are source accepted. A receiving-parent composition is still required; no global decrement.

## Exact receiving cut (prepared, not yet accepted)

`Raw134LdAcceptedBank.lean` imports the four accepted banks and exposes all 40 exact `compatible → WeightedBound 210002` leaf adapters. `raw134rf_1ld` in `parents.json` registers their literal rows and the three remaining block-FAR candidate recipes in `raw134_ld_block_specs.json`. The existing manual `agent46-raw13-cut.yml` dispatcher uses `target=multiParentCut,parent=raw134rf_1ld`. The `Raw134Rf_1LdBase.lean` parent checks the E1 first query at step 7; the emitter checks table identity for every bounded target. The parent still requires all finite certificates and composition to pass, not merely acceptance of the 40 hard leaves.

## Discovery (historical finite cut)

Independent reproduction of the existing side scanner, with boundary scanning enabled:

| Horizon | OPEN | last-hole | cycle | split |
|---:|---:|---:|---:|---:|
| 2000 | 16269 | 130613 | 423887 | 24816 |
| 15000 | 16200 | 130621 | 423948 | 24816 |

At 15000 the OPEN physical mass is 1664400; last-hole halt mass 3265525, cycle mass 219745500, split halt-branch mass 19465200. Their sum is the physical parent mass. Largest last-hole query step 7904. Intended weighted bound 20000.

At 2000, the basic late-state / primitive-FAR descriptor bank (20000 triples limit) gives 5542 late-state and 10582 FAR candidates, leaving 145. Of these, 135 survive at 15000; the first 150 extended block-RLE recipes (12000 triples limit) give 92 further candidate certificates, leaving 43. Three forward block-FAR discovery recipes reduce the remaining candidate gap to 40:

| Literal | width | runs | cap | mod | flip | descriptor |
|---|---:|---:|---:|---:|---|---|
| 1RB0LA1RC1LA0RD0RF1RE---0RF0LB1LD1RA | 2 | 3 | 1 | 1 | true | suffix |
| 1RB0LE1RC1RC0RD---1RE1LD0RF0LF1LD1LA | 1 | 3 | 1 | 1 | false | suffix |
| 1RB0LF1RC---0RD0RB1RE0LA0RF1RF1LD0RE | 4 | 8 | 1 | 1 | false | suffix |

These require original-source acceptance; width 1 in particular needs an accepted backend or another recipe. No formal decision is claimed. Remaining 40 cylinders are all one-hole C1 tables (mass 1000), sharing the template `1RB{A1}1RC0LB0RD---1RE{D1}0RF{E1}1LD{F1}`; the exact varying slots are in raw134_ld_frontier.tsv.

## Two exact section systems

Fix A1=1LA, D1=1RA, E1=1LA. F1=1RA (RA) or 1LC (LC). At C0 let L,R denote nearest-first tape strictly to the left/right of the scanned zero. The authentic entry is (11,empty) at step 2. For arbitrary explicit right prefixes with untouched suffix V:

- R=b1V: after 6 steps B1 with left L and right 01V. For L=1^n0U, a B1 sweep of n+2 steps returns C0 with (1U,0^(n+1)1V).
- R=000V: after 10 steps B1 with L and 011V; the same sweep gives (1U,0^(n+1)11V).
- R=101V: after 7 steps return (1L,00V).
- R=1000V: after 4 steps return (1110L,V).
- R=1001V: after 4 steps reach the hole C1.
- RA: 0011V -> (1L,001V), 11 steps; 00101V -> (110L,00V), 9 steps; 001000V -> (111010L,V), 6 steps; 001001V reaches C1 in 6.
- LC: 001V -> (10L,1V), 4 steps.

For L=1^n ending at implicit blank, the sweep output left is [1]. Implicit right padding must be handled explicitly in any global source theorem; the displayed local equations use literal prefixes.

Raw134LdSection.lean contains 13 exact lemmas (entry, local returns/gates, arbitrary finite B sweep). All compiled in Lean 4.36.0-rc2 against a local reproduction of the computational SweepPumping definitions and its sweep theorem. Axiom output [propext] for local returns and [propext, Quot.sound] for sweeps. Original-source dependency closure has not yet been checked. Primitive simulation matched 2999 successive section returns for each variant. No unbounded exclusion follows from this.

A right-only overapproximation allowing arbitrary sweep lengths gives spurious forbidden prefixes; coupling to left-run lengths matters. Several thousand finite primitive/macro descriptor combinations failed on the two variants. The new common trace **reaches a terminal gate**, so a nonhalting invariant for these two rows cannot exist. The D1=0RD quartet is handled by the separate four-phase word recurrence above. The RF trio and distinct row 39 are source-accepted nonhalting leaves; do not reuse the false all-time safety target. No global decrement.
