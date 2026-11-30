# Raw40 A1=0LE/E0=0RA: final two counter leaves, paper proofs

**Status:** two all-completions nonhalting proofs at the mathematical/local-macro level, with exact finite premises executed in JavaScript. Original-source Lean acceptance is outstanding. These are the last two members of the 16-element unresolved list in `e0-0LE-0RA-discovery-bank.json` without an existing symbolic candidate. No full five-hole child Cover, weighted maximum, Raw40 parent Cover, or global roster decrement is asserted.

The checker [check_e00ra_last_two.cjs](check_e00ra_last_two.cjs) checks every bounded transition used below, rejecting any undefined transition or read of an unknown suffix. A word denotes cells starting at head coordinate zero; unspecified outer cells are blank only when explicitly stated. Local macros with unknown outer cells are valid uniformly over those cells, since no such cell is read or written. Each home configuration has state A, head 0, and all cells strictly to its left blank. The following arguments induct over arbitrary finite words, not a bounded trajectory.

## ID 1928 — binary carry and exact drain

Table: `1RB0LE_1RC1RB_0RD0RF_1LD1LA_0RA1LE_---0LD`; sole hole F0.

Let P=01100, Z=000, U=100, T0=01, T1=11. The invariant is the home language P (Z|U)* (T0|T1). Blank entry reaches P T0 after exactly 58 ordinary transitions.

Write any suffix as U^k V, where V starts with Z or is T0 or T1. For the first two cases write V=0 X. The following local actions are checked at the indicated initial state, with arbitrary untouched tails:

| Input prefix, state A | Steps | Output prefix | Final state and relative head |
|---|---:|---|---|
| 011001 | 6 | 111101 | A, 4 |
| 01001 | 5 | 11101 | A, 3 |
| 01000 | 8 | 10111 | E, 0 |
| 011000 | 9 | 110111 | E, 1 |

Every E1 preserves the scanned one and moves left; E0 preserves zero and returns right in A. On returning to A at the leftmost one, A1 followed by E0 clears that one and returns to the same head, in two moves.

**Carry to a zero:** if k=0, the fourth macro applies directly to P 0 X. It leaves E at 1, scans two ones and the blank at -1, and clears the first one, producing 0 1 0 111 X in 14 moves. If k>0, the first macro puts A at 4 with four ones to its left. The second macro applies k-1 times (the next digit begins with one), adding three ones and moving the head three cells each time. The third macro then consumes the last U and the first zero of V. Thus it produces E at relative head 3k+1, with all cells 0 through that head equal to one, followed by 0 111 X. Sweeping and clearing give
`0 1^(3k+1) 0 111 X`, after exactly 8k+14 moves.

**Overflow:** if V=T1, the first macro followed by k applications of the second places A at 4+3k on 011, with only blank cells to the right of that word. The fourth macro (using the implicit three zeros) produces E at 5+3k. The same sweep and clearing give `0 1^(3k+5) 0 111` in 8k+24 moves.

**Drain:** for a>=1 the home word `0 1^a 0 11 Y` maps to `0 1^(a-1) 0 110 Y` in 2a+10 moves. Indeed A0, B1 repeated a times, B0 put C at a+2; the checked C macro on 11 with two left ones executes C1,F1,D0,D1,A1 and reaches E at a-1. The E sweep visits a ones and a blank; the A1/E0 pair clears the first one. For a=0, use the four-step C macro (omit its last A1), then A1/E0 at the left boundary, giving `0110Y` in eight moves. Iteration consequently gives `0110 0^a Y` in a^2+11a+8 moves for every a>=0.

Apply this drain to the carry result with Y=1X (or Y=1 for overflow). The exact three home returns are:
- P U^k Z R -> P Z^k U R;
- P U^k T0 -> P Z^k T1;
- P U^k T1 -> P Z^(k+1) T0.

The first two costs are (8k+14)+(3k+1)^2+11(3k+1)+8; the overflow cost is (8k+24)+(3k+5)^2+11(3k+5)+8. Every cost is positive and finite; every action uses a defined entry, including F1 rather than F0. The invariant is closed for all lengths. Induction therefore produces arbitrarily many live ordinary steps from blank. The entire F0-open cylinder is nonhalting under every completion.

## ID 2482 — finite digit alphabet with unrestricted carry depth

Table: `1RB0LE_1RC1RF_0RD---_1LD1LA_0RA1LE_1RA0LA`; sole hole C1.

Let P=0001, O=11111, and D consist of these sixteen five-bit words:
`{1111,0111,1011,0011,1100,0100,1000,0000} {0,1}`.
The home language is P D*, reached at blank entry after exactly 16 moves.

The seven-step carry macro transforms P 00001 into O P, moving A right by five. It never reads beyond its finite displayed prefix. Thus for k leading copies of 00001 it gives O^k P, with A at 5k and the remaining suffix unchanged.

If the next digit is d!=00001, the checker gives a finite local A-to-E macro on P d, writing W(d), placing E at h(d), and costing b(d). Each W has nine bits and cells 0 through h(d) are all ones. It also verifies a direct home return P d -> P S(d) costing c(d) when k=0. The entire table is:

| d (x is either bit) | W | h | b | S | c |
|---|---|---:|---:|---|---:|
| 1111x | 11100111x | 2 | 8 | 0111x | 38 |
| 0111x | 11111011x | 4 | 8 | 1011x | 24 |
| 1011x | 11100011x | 2 | 8 | 0011x | 38 |
| 0011x | 11111100x | 5 | 11 | 1100x | 28 |
| 1100x | 11100100x | 2 | 8 | 0100x | 38 |
| 0100x | 11111000x | 4 | 8 | 1000x | 24 |
| 1000x | 11100000x | 2 | 8 | 0000x | 38 |
| 00000 | 111110111 | 4 | 14 | 10111 | 30 |

An exhausted suffix is the same as a padded 00000, with implicit zeros beyond. This case is checked separately.

For k>=1, after the local macro the tape is O^k W(d) R and E is at 5k+h(d). The E sweep over 5k+h(d)+1 ones and the left blank returns A to coordinate zero. The checked ten-step reset on the first four ones transforms 1111 to P without reading any later cell. The complete return is thus
`P O^(k-1) (1 W(d)) R`.
The checker verifies that the ten-bit word 1 W(d) splits into two members of D for every noncarry d, and that S(d) belongs to D. The k>=1 cost is exactly 12k+b(d)+h(d)+12; k=0 costs c(d). For an exhausted suffix take d=00000 and R empty. Consequently the home language is closed under positive finite returns for every finite digit word, regardless of carry length. All visited entries are defined, so no completion of C1 can halt.

## Integration boundary

The 14 other previously unresolved open IDs have candidate proofs in `Raw40E00RABase4.lean` (253,1520,2423), `Raw40E00RABinary.lean` (1598,2611,2740,2845), `Raw40E00RATernary.lean` (2478,2538,2799), `Raw40E00RAQuaternary.lean` (2718,2734,2735), and `Raw40E00RA2015.lean` (2015). These two derivations remove the final mathematical discovery gaps in the frozen 2862-open bank, subject to exact source assembly of all prior classifications. The candidate partition is 2637 FAR + 208 compact + 1 late + 16 symbolic = 2862. The bank's existing late witness candidate has weighted score 3124. Do not claim this is a source-accepted exact maximum until every certificate, literal mapping, tree hash, and attaining trace has passed the original-source Lean check. In particular, the local execution environment did not provide a working Lean runtime during this invocation.

Reproduce finite premises with `node im-results/agent19-raw40-cut/check_e00ra_last_two.cjs`. The checker was executed successfully before committing it. The infinite steps follow from the explicit inductive arguments above, not from JavaScript replay of selected carry lengths.
