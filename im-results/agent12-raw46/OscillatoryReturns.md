# Two oscillatory return proofs for C1=0RA

These are the last two one-hole leaves in the full-depth canonical census after the five extended-modulus FAR candidates. The proofs below use only the assigned transitions and apply to **every** completion of the missing entry. They are mathematical sweep proofs, not yet kernel-accepted Lean certificates.

## Leaf X: A1 unassigned

Exact source: `1RB---1RC0RE0RD0RA1LD0LC0LA0LF1LE1LE`.

Let (X(h,k)) denote state A at position (h), with ones precisely at (h+2,h+4,\ldots,h+4k), all other cells zero. In particular (X(0,0)) is the blank configuration.

**Return:** (X(h,k)\to^{10k+14}X(h-2,k+1)).

1. Rightward phase. Each six-step word of transitions A0,B0,C1,A0,B1,E0 maps a local alternating segment `001010` to `110100` and advances the A head by four. More precisely after (i\le k) such words, cells (h\) through (h+4i-1) spell ((1101)^i), the head is at (h+4i) on zero, the remaining ones are at (h+4i+2,h+4i+4,\ldots,h+4k). The step word reads C1, B1 and E0 because the next pair is available and the cell immediately after B1 is zero. This proves the phase by induction (including the last pair, with blank exterior).
2. Seven-step right cap: from A at (p=h+4k), all cells at or right of (p) zero. The word A0,B0,C0,D0,D0,D1,C1 gives A at (p+1) with cell (p) zero and ones at (p+2,p+3); no cell left of (p) changes. Apply A0,B1, placing E at (p+3) on one and writing one at (p+1), zero at (p+2).
3. Leftward phase. At this point all odd-offset cells (h+1,h+3,\ldots,p+3) are one, because each `1101` block has both odd positions one, and the cap supplies its last two. Each E1,F0-or-F1 pair clears the current odd cell, writes one at its even left neighbor, and moves E left by two. After (2k+2) pairs E is at (h-1), a zero. E0 moves to A at (h-2). All odd offsets are now zero; the ones are precisely (h,h+2,\ldots,p+2). This is (X(h-2,k+1)).

Count: (6k+7+2+2(2k+2)+1=10k+14). Hence at times (5k^2+9k) from blank, the configuration is (X(-2k,k)). A1 is never queried.

## Leaf Y: F1 unassigned

Exact source: `1RB1RC1RC1LE0RD0RA1LD0LC1LB0LF0LE---`.

Let (Y(h,k)) be A at (h), ones at (h-3,h-5,\ldots,h-2k-1) and all cells (h+1,\ldots,h+2k+2), with no other ones. Seven steps A0,B0,C0,D0,D0,D1,C1 from blank give (Y(1,0)).

**Return:** (Y(h,k)\to^{10k+20}Y(h,k+1)).

1. Starting at A head (h), the four-step word A0,B1,E1,F0 leaves E at (h-2), zeros at (h,h-1), and preserves the two blocks. The left block has ones at odd distances from (h), beginning distance 3. Repeat E0,B1 exactly (k) times: at each even-distance zero E writes one, then B on the adjacent left one preserves it and goes left to E on the next zero. At the end E is at (h-2k-2), with zero beyond the block. Execute E0,B0,C1, which writes a one at (h-2k-3), clears its right neighbor and reaches A at (h-2k-2). The (k) subsequent A1,C1 pairs traverse the now-contiguous interior rightward, leaving alternating ones in positions (h-2k-3,h-2k-1,\ldots,h-3). A reaches (h-1), which is zero, and (h) is zero. The right block is unchanged. Total (4k+7) steps.
2. Execute A0,B0,C1 from head (h-1), leaving ones at (h-1,h), clearing the first cell (h+1) of the right block, and reaching A at (h+2). Repeat A1,C1 for (k) pairs, preserving the even-distance one and clearing the next odd-distance one, until A reaches (h+2k+2) (last one of the old right block). A1 then moves to C on blank (h+2k+3). This is the same C/D backward-fill mechanism as the growing-block proof: C on zero with a one immediately to the left and a zero immediately to the right runs C0,D0,D0,D1, sets the current and next cells to one, clears the preceding one and moves C two left. Starting at (h+2k+3), exactly (k+2) such words run, ending at C on the marker (h-1) (one). C1 clears it and returns A to (h). The right block is now contiguous from (h+1) to (h+2k+4). The left alternating block from phase 1 is untouched.
   
Count: ((4k+7)+(3+2k+1+4(k+2)+1)=10k+20). Thus at times (7+5k^2+15k) the configuration is (Y(1,k)). F1 is never queried: the only F access is F0 at the zero cell (h-1) in phase 1.

## Reproducible checks

Independent direct set-of-ones simulation matched each complete return for (k=0,\ldots,1000) and (h\in\{-19,0,31\}), both leaves (6,006 tests). The induction above, rather than this bounded check, is the mathematical argument. Source acceptance and parent integration are separate obligations.
