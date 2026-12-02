# Raw132 LC pair-counter invariant: residuals 2551 and 7170

**Claim (paper proof, original transition tables; Lean source pending compilation):** every completion of either one-hole table below runs forever from the blank tape. No query of E1 occurs. Consequently each entire literal cylinder satisfies a weighted Cover at every B. This is a local contribution toward the LC child joins, not a full Raw132 or Canonical37 decrement.

| Residual | D1 branch | Exact literal |
|---|---|---|
| 2551 | 0LE | `1RB1LC_1RC1RA_0RD0LF_0RE0LE_1LC---_0RB1LF` |
| 7170 | 1LE | `1RB1LC_1RC1RA_0RD0LF_0RE1LE_1LC---_0RB1LF` |

Both occur in the frozen [LC residual ledger](LC-residuals.tsv). They are internal packed-audit hard leaves, not claims of new community holdout decisions. The two exact literals are absent from the maintainer's 1094-literal expanded roster. The one unresolved slot is E1. The source draft [Raw132LCPairCounter.lean](Raw132LCPairCounter.lean) is intended to compile against the existing original projected zipper, bit-equivalence and weighted Cover adapters; it has not yet been kernel accepted. Local shell/Python returned ClientError before execution, so use the existing shared standalone source gate rather than a new workflow.

## Unbounded invariant and exact return map

Fix the left marker at cell -1 and the return head at cell 0 in state A. All cells left of -1 are zero, cell -1 is one. Encode the right half INCLUDING the current cell as an eventually all-a word in paired digits a=00, b=01, c=10, d=11. Trailing a padding is immaterial.

Define Good by the single local/suffix rule: **every occurrence of a or c is followed either by an all-a suffix or by c/d**. This implies no ab or cb, and if aa or ca occurs then every later digit is a. This is a regular language of arbitrary length, not a bound on tape width or a statistical orbit property.

From the blank tape the first 15 primitive transitions are
`A0 B0 C0 D0 E0 C0 D1 E0 C0 D1 E0 C1 F1 F0 B1`.
The original head is now at cell 1, with cell 0 the left marker. Relative to the new origin the word is b a∞ (2551) or b d a∞ (7170). Both satisfy Good.

At a return, let k be the length of the initial b-run. It is finite because the word is eventually a. Each b=01 is consumed by A0 B1 in two transitions, replacing it by d=11 and advancing two cells. The head now has 2k+1 consecutive ones on the left, followed by the blank zero. There are exactly the following cases; x is c or d, and w is the untouched suffix.

| Before | After | Primitive cost |
|---|---|---|
| c w (k=0) | a w | 8 |
| d w (k=0) | b w | 8 |
| b^k x w (k≥1) | d^(k-1) c x w | 4k+4 |
| b^k a c w | d^(k+1) a w | 4k+8 |
| b^k a d w | d^(k+1) b w | 4k+8 |
| b^k a∞, D1=0LE | d^k c c a∞ | 4k+16 |
| b^k a∞, D1=1LE | d^k c d c a∞ | 4k+16 |

**Exhaustiveness.** Once the b-run ends the first digit is a, c or d. If it is a, Good says its suffix is all a or starts with c/d. Those are exactly the final four rows. No other right suffix is silently assumed.

**Primitive derivation.** Let x=2k be the scan head. For a leading one and k≥1, A1 C1 erase the previous cell x-1, leaving F at x-2 on the all-one left run. F1 traverses x consecutive ones down to the marker; F0 B1 restores the A hub. Thus the previous d becomes c; the current digit and all following bits are untouched. For k=0 the eight queries are A1 C1 F0 B0 C1 F1 F0 B1: the marker is temporarily erased and then restored, and the current bit is cleared. For ac or ad, A0 B0 C1 turn the initial 00 into 11 and clear the first bit of the next digit. F is at x+1; it traverses x+3 ones and F0 B1 restores the hub. The remainder is untouched. For the all-blank suffix, A0 B0 C0 D0 E0 C0 D1 E0 C0 D1 E0 C1 writes 10100 or 10111 on cells x through x+4, depending only on the D1 write bit, and leaves F at x. F1 traverses x+2 ones; F0 B1 restores the hub. This accounts for every cost including the initial 2k scan, and all E queries in these traces are E0. No unspecified transition is executed.

**Closure.** Replacing c by a has exactly the same Good obligation on its following suffix, and replacing d by b has none. For the k≥1 one-case the new c is followed by x∈{c,d}, while all newly prefixed d digits impose no restriction. For ac/ad the same c→a or d→b argument applies to the second digit, with a new unrestricted d prefix. Both blank expansion words satisfy Good directly. Untouched suffixes preserve all obligations. Thus the next return always exists, restores the left marker, satisfies Good and takes at least eight primitive transitions. Iterating gives arbitrarily long assigned-transition runs, so no compatible complete machine can halt.

## Reproduction and integration

[check_pair_counter.cjs](check_pair_counter.cjs) tests the two exact blank entries and all displayed cases against primitive transitions with finite arbitrary-tail sentinels. It also checks the symbolic Good rule on exhaustive small words; these tests are diagnostics, while the exhaustive case proof above establishes the unbounded result. The Lean source encodes the same proof with explicit primitive finite lemmas, an inductive F sweep, the regular invariant and original-machine compatibility.

After source acceptance, graft the two exact Cover exports into their respective D1=0LE and D1=1LE packed residual banks using literal equality. The other hard leaves of each sibling remain independent obligations. No full parent bound is claimed.
