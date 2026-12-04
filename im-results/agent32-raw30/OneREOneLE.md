# Raw30 C1=1RE, E0=1LE — exact hard frontier

The existing first-query scanner gives 512065 nodes: 9654 open, 102232 bounded, 369703 side cycles, 9140 closed, 21336 split. Of the 9654 open leaves, 9144 are ngram and 503 symmetric candidates. The seven hard residuals are indexed in scanner order below. All contain exactly one hole. The scanner output is discovery, not a checked Cover.

| Row | Literal | Status |
|---|---|---|
| 0 | `1RB1LA1RC0RF0RD1RE1LB0LB1LE0LA---0RE` | exact two-counter invariant (source gate pending) |
| 1 | `1RB0LA1RC1LA0RD1RE1LB1RF1LE0LB0RA---` | source-accepted opaque-tail pump |
| 2 | `1RB---1RC0LC0RD1RE1LB0RF1LE0LF0LB0RA` | exact 28-phase recurrence (source gate pending) |
| 3 | `1RB1RE1RC1RA0RD1RE1LB---1LE0LF0RA1LF` | source-accepted ternary invariant |
| 4 | `1RB1RE1RC1RA0RD1RE1LB---1LE0LF0RB1LF` | source-accepted ternary invariant |
| 5 | `1RB---1RC0LB0RD1RE1LB0LD1LE0RF0RA1RD` | source-accepted opaque-tail pump |
| 6 | `1RB0LA1RC---0RD1RE1LB1RA1LE1LF1RA0LC` | source-accepted opaque-tail pump |

## Three new unbounded witnesses

Use the nearest-first zipper, left includes current cell, right excludes it. For each row the authentic blank run reaches (q,L,P T) after s steps. The identical p-step transition maps (q,L,P X) to (q,L,P W X) for arbitrary suffix X. The replay refuses any query of opaque X; therefore the step sequence is independent of its value and length. Induction gives defined runs through times s+np, avoiding the missing transition in every completion.

| Row | s | p | q | L | P | W | T |
|---|---:|---:|---|---|---|---|---|
| 1 | 813 | 510 | A | 1111011111011 | 000101 | 001001000100 | 00100100010011 |
| 5 | 1197 | 372 | B | 11111111100111100111 | empty | 100010 | 000100010100000100010 |
| 6 | 348 | 357 | A | 111111111 | 0000000 | 0000000011111 | 0000000011111 |

The exact replay and generated Lean proofs are in OneREOneLEPumps.js and Raw30OneREOneLEPumps.lean. Open-term reductions use blocks of eight transitions, following the LF124 timeout repair. Source gate [47298222441](https://github.com/FlareZ123/bb6/actions/runs/47298222441) passed; these three witnesses do not by themselves establish the parent Cover. Existing OneREZeroLECounter has separately passed its source gate (47276840120).

## Shared ternary return invariant (rows 3 and 4)

Write G = (11|10|01)* (epsilon|1), with the word read from the current cell rightward. Row 3 returns in A with a zero immediately left; row 4 returns in B with an extra leading 1 before the G-word. The authentic seed at step 12 is respectively G-word 11101 and 1101. On a scan through leading 01-pairs the machine rewrites each to 11 and moves right two cells. The first 11 becomes 10, or first 10 becomes 01, followed by a leftward sweep to the original delimiter. A lone terminal 1 becomes 01; an empty terminal word becomes 11101. These operations preserve G including the finite blank boundary. The B version adds a one-step leading move and preserves its leading 1. Each return has positive cost. No omitted D1 is used.

The inductive grammar, exact variable-prefix kernels and positive return theorem in Raw30OneREOneLETernary.lean were locally checked with the repository's copied Z0/run0 definitions on Lean 4.36.0-rc2; original-machine transfer is submitted to the source gate. This is a new exact unbounded invariant, not a bounded-time estimate or a conjecture based on sample words. The two remaining hard rows are 0 and 2, subject also to acceptance of the five candidate proofs.

The first ternary gate 47298685971 checked all zipper-local lemmas but failed at the original-machine transfer because the Agent50Zipper namespace was not opened. The namespace import is corrected; rerun required.

Ternary source gate [47299127507](https://github.com/FlareZ123/bb6/actions/runs/47299127507) passed at 27925ffb65f57311849c70d411dc0b6b712dfb52. Five of seven hard literals are now source-accepted.

## Row 0: two-counter return closure

Define S_a(n,m) as E at the right boundary, left word 0^a 1^n 0 1^m, right empty. Authentic seed S_0(7,10) at step 490. The exact return map is:

| Domain | Destination | Primitive cost |
|---|---|---:|
| S_0(n,m), n>=6 | S_1(n-2,m+2) | 4n+3 |
| S_1(n,m), n>=6 | S_0(n-1,m+2) | 4n+4 |
| S_0(5,m) | S_1(3,m+1) | 12 |
| S_1(4,m) | S_1(5,m+1) | 18 |
| S_1(3,m), m>=8 | S_0(m-3,8) | 16m+14 |
| S_1(5,m), m>=8 | S_0(m-3,10) | 20m+38 |

The union of S_0(n>=5,m>=8) and S_1(n>=3,m>=8) is forward closed under these positive returns. The high-n rules follow from one A left transfer and one C right transfer plus a fixed bridge; they were checked with the exact copied zipper core locally. The two low-n resets are independent arbitrary-exponent symbolic certificates produced by adapting the existing LDPeriodicSweep generator to a different endpoint, checked by Agent46AutoPump's soundness theorem rather than affine interpolation. Source gate pending. This leaves row 2 as the only hard literal without a proposed unbounded proof. No global decrement claimed.

## Row 2: 28-phase affine epoch

At step 456 the blank run reaches B with empty left and right word (001)^7 0100100101. Define C(k) with right (001)^(7+28k) 0100100101. The 28 individual left-edge returns each advance the 001-prefix length by one and change the finite suffix according to a fixed cycle. Odd and even prefix lengths use different kernels. In each phase an extra two 001 blocks are transferred by one 12-step rightward kernel and one 10-step leftward kernel. A complete epoch, allowing an arbitrary extra pair count j, increases the prefix exponent 7+2j to 35+2j and costs 616j+7926. Consequently C(k) -> C(k+1) costs 8624k+7926. The proof generator OneREOneLER2.js derives 28 separate finite symbolic traces, each with a certified variable-length sweep, not merely a fit to sample epochs. Raw30OneREOneLER2.lean composes the phases and authentic seed into a nonhalting proof for the literal A1-hole table. Source acceptance pending. All seven original hard rows now have proposed unbounded proofs; five source-accepted already. This is not yet a full child Cover.

## Source-gate acceptance (2026-12-04)
All seven exact residuals now have accepted original-source Lean nonhalting theorems. Pumps 47298222441; ternary 47299127507; two-counter row 0 47300317385; 28-phase row 2 47300514026. Parent child-cover integration is still required. No claim of global BB(6) closure.

## Exhaustive child closure

All 24 shards and final assembly passed in [47301172528](https://github.com/FlareZ123/bb6/actions/runs/47301172528) at source 7262286e9f9a312f18f333ce29f0a346d32f5ef7. Artifact raw30-packed-OneREOneLE ID 15825407726, ZIP SHA256 1140e80902ebb2cb4fab3f4a6a53da7cf118a3399b0e6ca6eae95dc3834e8b6c, weighted bound 2000. All seven manual proofs are integrated. The OneRE parent cut now has an accepted child; parent conditional composition is separately gated. No top-level Raw30 or global representative decrement.
