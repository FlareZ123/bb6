# Raw46 / C1=0RE: last diagnostic residual is nonhalting

**Result (source accepted).** The partial table
`1RB1LE1RC0RB0RD0RE1LD0LC1LF1LA0LA---`, with only F1 unspecified, never halts for **every** completion. The proof is an unbounded tape invariant, not a simulation cutoff.

## Diagnostic context

A depth-six traversal with horizon 1000 of the C1=0RE child (first query E0 after 7 moves, 24 ordinary assignments) gives 297,937 nodes including the initial split: 12,414 splits, 182,711 translated cycles, 50,668 state closures, 46,610 last-hole queries, and 5,534 horizon leaves. The existing base FAR bank classifies 5,498 of those horizon leaves and the extended bank classifies another 35. The remaining exact table is the one above. These counts are computational diagnostics, not accepted Lean cut certificates. See `zero_re_hex_counter.cjs` for direct reproduction of the census and tests.

## Exact tape-return lemma

Write `F[L | 0 1^m]` for state F reading the displayed zero, with left half-tape L listed nearest-first and implicit infinite zeros beyond both words. Here m >= 2. At time 8 on the blank tape we reach F[empty | 0 111], by A0 B0 C0 D0 D0 D1 C1 E0.

The allowed left words are strings of four-bit digits, low digit first, with digit values 0,1,14,15 encoded as 0000,1000,0111,1111. High zero padding is immaterial. Regard the four values as abstract digits 0,1,2,3 in that order. The exact return increments the abstract base-four counter and increases m by 3. Let k be the number of leading 1111 digits. Write Z=0^(4k), O=1^(4k).

* If the next digit is 0 or 14, the return maps O 0 T to Z 1 T, cost 8k+2m+14. An exhausted finite word has implicit zero next digit and is covered by the same formula.
* If the next digit is 1, the return maps O 1000 T to Z 0111 T, cost 8k+2m+22.

The next digit cannot be 15 by maximality of k. Both maps preserve the digit language, including overflow. No F1 occurs.

### Verification from the original transitions

The initial F0 moves left to A. Each four-cell block 1111 is crossed by A1 E1 A1 E1, without changing its cells, so this consumes 4k steps and leaves A scanning the next digit.

If this is 0, A0 writes 1 and moves right to B; B1 clears the 4k old ones while moving right. After these 1+4k steps B is scanning the original zero with updated left tape Z 1 T.

If the next digit is 1000, the local sequence A1 E0 F0 A0 B0 C1 E1 A0 transforms it to 111 T on the left of the current B cell; the rightward B1 sweep over 4k+1 ones puts the head at the original zero with updated left tape Z 0111 T. This sequence reads F0 (the second zero of the digit), never F1. Its cost after the 4k leftward moves is 8+4k+1.

In both cases the remaining configuration is B[L' | 0 1^m]. The following independent right-bank return holds for every L' and m>=2:
1. B0 C1 E1 A0 reaches B at offset 2 with cells 0 and 1 set to 1.
2. B1 repeated m-1 times clears cells 2 through m and reaches the blank at m+1.
3. B0 C0 D0 D0 D1 C0 D0 reaches D at offset m, with zero at m and three ones immediately to its right.
4. D0 repeated m-1 times fills cells m through 2 and reaches D at offset 1.
5. D1 C1 E0 returns to F at offset 0 with right bank 0 1^(m+3), and leaves L' unchanged.

The cost of this independent return is 4+(m-1)+7+(m-1)+3=2m+12. Adding the first F0 and carry/update costs gives the two asserted formulas. Every step uses an assigned transition. The blank entry and positive-cost return inductively give arbitrarily long defined runs, proving nonhalting for every F1 completion.

Equivalently, after j complete returns the left tape represents j in the restricted digit alphabet and the right run has length 3(j+1). This supplies an exact, unbounded, blank-rooted inductive invariant.

## Formal source acceptance

`Raw46ZeroRECounter.lean` proves `BB6.Agent12Raw46.ZeroRECounter.never` for every compatible completion and `safe (B : Nat)` for every weighted bound. The pinned source-closure run [46929119310](https://github.com/FlareZ123/bb6/actions/runs/46929119310), at `c70a3c8587c781e4d77299fdadc3915def7db61a`, passed the standard-axiom audit for `safe`. Standalone artifact 15632536807 (SHA-256 `d61e6e8aed870b1c7c8d87a55d42bfb8a613199a220ac27bfe1bb2a5232f389d`); compiled closure 15631972116 (SHA-256 `bd8129f2c1b4694a84ce960003b5e11c477426f78de18e12de3bb92d3788f67d`). The earlier run 46927959749 failed at one list-length equality, repaired in the accepted source revision.

## Consequence and remaining obligation

The sole outstanding depth-six horizon residual has a direct nonhalting proof. Thus **every** horizon leaf of this specific diagnostic cut now has either a finite automaton candidate or the counter proof above. The next task is to consume the accepted source-level certificate in the existing packed proof pipeline at bound 7014 (or a weaker 120000). No whole-parent Cover, accepted removal from Canonical37, or change in the certified BB(6) bound is claimed before kernel checking and integration.
