# Exact E-return reduction of current holdout group 1

Machine: `1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC`, first literal of the maintainer's 2026-11-29 515-group roster, not among the nine pending decisions. Raw10 descendant (A0=1RB, B0=1LC). Its only halting query is E0.

**Status:** mathematical derivation and differential regression, not a source-accepted Lean certificate or holdout decision. The reduction gives an exact regular-language halt gate and deterministic two-stack return system. Avoidance from the authentic seed remains open.

## Representation

At E scanning 1, represent cells strictly left and right of the head by nearest-first strings L,R, implicitly padded with zeros. The blank start reaches E1 after four ordinary moves with L=R=1. Every ordinary entry into E is D0=1RE, so L starts with 1. Write L=1^c T, c>=1, T starts with zero.

## Exact return rules

E1 clears its cell and moves left into B; B1 sweeps over exactly c ones. B0 fills the first zero, entering C immediately to its left. The following cases exhaust the options:

* T=010U: next E1 has L'=1U, R'=1^(c+1)0R in c+4 ordinary steps (C1,D0).
* T=011U: next E1 has L'=110U, R'=1^(c-1)0R in c+8 steps (C1,D1,A1,F1,C1,D0).
* T=00U: C0,D1 instead enter A with left stack P=01U and scanned-inclusive right word W=1^c0R, after c+4 steps.

In the third case this exhaustive scan table uses P strictly to the left and W including the scanned cell. All displayed words are prefixes; V is the unconsumed suffix. The first two rows continue at A and add their cost; all later rows terminate at E. A0 rows can occur only after at least one continuation, so P=010Q at that point (including after the 1101 row).

| W | State and new stacks | Ordinary cost |
|---|---|---:|
| 101V | A: P'=010P, W'=V | 5 |
| 1101V | A: P'=0101P, W'=V | 4 |
| 111V | E1: L'=11P, R'=V | 4 |
| 100bV | E scanning b: L'=110P, R'=V | 5 |
| 1100bV | E scanning b: L'=1101P, R'=V | 4 |
| 00V, P=010Q | E1: L'=110Q, R'=1V | 4 |
| 01V, P=010Q | E1: L'=1Q, R'=111V | 6 |

For example 101 follows A1,F0,F1,C0,D1 and writes 010 in physical left-to-right order; 1101 follows A1,F1,C0,D1 and writes 1010. The 111 case follows A1,F1,C1,D0. The 100b case follows A1,F0,F1,C0,D0 and the 1100b case A1,F1,C0,D0. The 00 case follows A0,B0,C1,D0, and 01 follows A0,B1,B1,B0,C1,D0. These local paths depend only on the displayed cells and leave the remainder unchanged. Each continuation consumes a positive number of 1s, so the scan terminates for finite-support tape. Cases with b=0 reach E0; the next query halts. Listed costs exclude that halt query.

A return hits E0 **if and only if** T starts 00 and the zero-padded W=1^c0R begins a word in the regular language

```
(101|1101)*(1000|11000)
```

All other returns reach E1 and preserve L starting with 1, hence can be iterated. One sufficient single-return safety condition is that W has no internal 000 and ends in 01 before zero padding, with at least two runs of ones: the only possible bad prefix would start at the final singleton 1, which cannot be reached by continuations because their last consumed cell is 1 and the final singleton has a preceding 0. This condition is not claimed inductive.

## Open obligation

Find an inductive refinement of the regular halt gate or a reachable E0 witness. A naive invariant restricting R to no triple-zero gap, final singleton 1 separated by one zero from a penultimate run of length 2 or 3, and c in {1,2,3}, fails closure: L=1,R=101101 returns L'=101,R'=111101. A longer simulation is not a solution.