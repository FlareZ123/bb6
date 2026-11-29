# Raw45: three exact alternating-sweep growth cylinders

**Agent 17, 29 November 2026.** Complete elementary all-time growth proof in the literal partial-machine semantics; exact finite packet regression passed; companion Lean source **not yet kernel compiled**. These three depth-four survivors from [Agent24's frontier](../agent24-raw45/depth4-250step-frontier.md) have an explicit common induction, not a finite-run extrapolation. They must be integrated into the source-accepted Raw45 proof bank before claiming a formal frontier decrement.

## Claim

The three literal tables

```
1RB1LB_1RC0LA_0RD1RE_1LD1RB_1RC---_------
1RB1LB_1RC0LA_0RD1RE_1LD1RB_0LD---_------
1RB1LB_1RC0LA_0RD1RE_1LD1RB_1RD---_------
```

are nonhalting under every completion of the three undefined entries E1,F0,F1. Each therefore gives an unconditional mathematical weighted bound for any finite score threshold, since no compatible completion ever halts. The three cylinders are pairwise disjoint because E0 differs, so their gross union has 3*25^3=46,875 literal physical completions. This is **not** a verified marginal count against any other certificate bank.

## Induction in physical coordinates

For even length L=4k+2, let the phase be state C scanning the blank immediately to the right of an all-one interval of length L, with the rest of the tape blank. Translate coordinates so the interval is [0,L-1] and the head is at L.

The blank machine first enters phase k=0 after two steps A0,B0. The following three-part epoch is exact for all k.

1. **Setup (4 moves):** C0 at L writes 0 and moves right to D; D0 at L+1 writes 1 and moves left; D0 at L writes 1 and moves left; D1 at L-1 moves right to B at L. Now [0,L+1] is all ones.
2. **Left sweep and turn (L+3 moves):** for each j=L,L-2,...,2, B1 at j clears that cell and moves left to A, and A1 at j-1 preserves 1 and moves left to B. Then B1 at 0 clears it and moves left to A at -1, A0 writes 1 at -1 and moves right to B0 at 0, and B0 restores 1 at 0 and moves right to C at 1. Hence -1,0 and all odd cells through L+1 are 1, while even cells 2,4,...,L are zero. The untouched right side is blank.
3. **Right sweep:** C starts at odd cell 1. Write m=L/2+1=2k+2; there are m zero cells at 2,4,...,L+2 to fill, the final one being the previously blank cell L+2.
   - E0=1RC: from each odd j, C1 moves right to E0 at j+1, and E0 writes 1 and moves right to C at j+2. Repeat m times (2m=L+2 steps).
   - E0=0LD: C1 moves right to E0 at j+1; E0 preserves the zero and moves left to D1 at j; D1 moves right to B0 at j+1; B0 fills 1 and moves right to C at j+2. Repeat m times (4m=2L+4 steps).
   - E0=1RD: C1 moves right to E0 at j+1; E0 writes 1 and moves right to D1 at j+2; D1 preserves 1 and moves right to B0 at j+3; B0 fills 1 and moves right to C at j+4. Each packet fills two consecutive zero cells. Because m is even, repeat m/2 times (2m=L+2 steps); the intermediate odd D1 cell is always within [1,L+1], including the final packet.

Every instruction in these lists is defined; in particular E is only consulted at a zero. At the end, state C scans blank at L+3, and the all-one interval is [-1,L+2], of length L+4. Translating gives the next phase. The exact epoch duration is 2L+9=8k+13 for E0=1RC/1RD and 3L+11=12k+17 for E0=0LD. This yields arbitrarily long defined paths and therefore nonhalting for every completion, by determinism. Closed epoch times measured from the blank start are respectively 2+4k^2+9k and 2+6k^2+11k.

## Original-source certificate route

[Raw45Alternating.lean](Raw45Alternating.lean) instantiates the existing source `SweepPumping` module with the actual projected zipper (left list includes scanned cell). Let P=11, H=10, J=01 and use the phase `C,[0]++rep P (2k+1),[]`. The arbitrary-tail setup and turn have four and three moves. The left transfer has a fixed one-bit head frame and converts P into H; the right transfers convert J into P, or JJ into PP for 1RD. The final packet uses the implicit blank beyond the explicit right word. Thus the proposed formal proof uses the existing general sweep induction rather than asking Lean to reduce an unbounded raw computation. It exposes `never` and `cover` for all three variants. No Lean compiler outcome is claimed here.

The exact finite regression [check.mjs](check.mjs) uses the same zipper move semantics as `SweepPumping.move0` and executes the literal table. Run `node check.mjs`. On 29 November the exact same function was executed in the JavaScript tool runtime and passed **24,381** packet checks (all binary tail words of length <=5, including empty), plus **300** consecutive blank-origin epochs (100 per variant). These are supplementary tests; the proof above is independent of this finite bound.

## Next proof edge

Compile the companion Lean file with 4.36.0-rc2 against `im-results/agent31-three-hole-tnf/SweepPumping.lean` and its original source imports. Check all four axiom profiles for only the standard axioms. Then identify exact literal membership of these three leaves in the latest Raw45 split tree and graft the three Covers. Do not infer a global Canonical37 decrement: the other Raw45 branches remain open. The local shell and Python execution boundaries returned ClientError in this invocation; the JavaScript runtime worked. No source acceptance or external novelty is claimed yet.
