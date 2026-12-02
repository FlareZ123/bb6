# Raw133 E0=0RE E1=0LF: two nonhalting leaves

The following one-hole tables never query F1 from blank input; all completions are nonhalting (paper proof; Lean acceptance pending).

    1RB0LB1RC1LD0RD0RC1LE1LB0RE0LF0LA---
    1RB0LD1RC1LD0RD0RC1LE1LB0RE0LF0LA---

## Primitive return

At F0 at coordinate 0, assume the right half is blank and the left half (near to far) is 1^n 0^g U, n>=2, where U starts with 1, or the gap is infinite blank. F0 moves left to A1, which erases cell -1 and moves left. B1 and D1 alternate moving left and preserve the remaining ones. After n+1 transitions the head is at -(n+1). The first table reaches D0 if n is even and B0 if odd; the second reaches B0 if n is even and D0 if odd.

B0 writes 1 and moves right to C1 at -n (c=1). In the D0 case (c=3), assume at least three gap zeros; nine transitions D0,E0,E1,F0,A0,B0,C0,D1,B0 write ones at -(n+1), -(n+2), -(n+3), preserve -n and finish at C1 at -n. C1 clears the n-1 ones to its rightward sweep, ending at C0 at -1. Eleven transitions C0,D0,E0,E1,F0,A0,B0,C0,D0,E0,E1 end at F0 at 0, restore -1,-2 to 1 and leave nonnegative cells blank. Thus the exact return is

    F0(1^n 0^g U, blank) -> F0(11 0^(n-2) 1^c 0^(g-c) U, blank)

in 2n+12 steps for c=1 or 2n+20 for c=3; the infinite gap case omits terminal zeros. The six-step blank entry reaches F0 with left 11. No F1 is read in these returns.

## Mutually recursive invariant

Let c0=3 for the first table and c0=1 for the second; c1=4-c0. A head run has type s=0 for n=2+4k and s=1 for n=2+c0+4k. The actual branch uses c=c_s. Define languages R_s of positive gap/run pairs, both containing the empty word. Four constructors for a first pair (g,m) are:

| g mod 4 | m mod 4 | rest type |
|---|---|---|
| c_s | 0 | 1-s |
| c_s | c_(1-s) | s |
| 0 | 0 | s |
| 0 | c_s | 1-s |

Require the tail after the head run to belong to R_s. Every first gap is at least c_s. If g>c_s then decrementing it by c_s changes its language type to 1-s, by the four rows.

If n=2, s=0. For empty tail or g>c0, the next head is 2+c0 with tail type 1. If g=c0, merging the new run with m gives 2+c0+m: type 1 if m is a multiple of four, type 0 if m has residue c1. The first two rows supply the corresponding rest type.

If n>2, the next head is 2. Its first gap n-2 is a positive multiple of four for s=0 or has residue c0 for s=1. For infinite gap or g>c_s the inserted run is c_s and the rest has type 1-s. This is row four of R_0 for s=0, row two for s=1. For g=c_s the inserted run merges with m. Its residue is c_s when m is a multiple of four (rest type 1-s), or zero when m has residue c_(1-s) (rest type s). These are exactly the applicable rows of R_0. Preservation is complete, including blank tails.

Starting with head 11 of type 0 and empty tail, concatenate positive primitive returns to obtain arbitrarily long defined prefixes, independent of F1. Every F1 completion, including a halt, is nonhalting.

## Discovery context and next gates

Parent: 1RB---1RC---0RD---1LE---0RE0LF------. Native late-state boundary scan at cut 6, horizon 1000, depth 6: 11,486 open nodes, 83,772 last-hole, 259,412 cycle, 66,576 late-state, 18,315 split. Ordinary two-stack descriptors closed 11,315 open nodes; extended block-RLE closed 168 more. Discovery leaves three exact tables; the third, 1RB0LD1RC0RB0RD0RA1LE1LB0RE0LF1LA---, remains open. These discovery counts are not kernel-checked. Next: Lean primitive return and language preservation, third leaf, then full parent Cover.

## Third residual: finite exact F1 query, 2026-12-02

The previously open literal `1RB0LD1RC0RB0RD0RA1LE1LB0RE0LF1LA---` first reads F1 at **119,675** ordinary transitions, head -7. Filling the hole with halt gives that exact halting length; any ordinary completion gives a total nonhalting machine. Thus its cylinder admits a uniform weighted bound 120000 (slack at least 6). No claim that this bound was checked yet.

The new [generator](generate_zero_lf_finite.cjs) discovers three length-four same-direction motifs. In head-inclusive left encoding, each motif keeps the scanned bit fixed, transfers a 4-cell repeated pattern from the scanned side to the opposite side, and costs 4 steps per repeat. Motifs: B0 right consumes 1010, writes 0101; E1 left consumes 0101, writes 1010; B1 right consumes 0101, writes 1010. The words are near-to-far. These local equations hold for arbitrary unchanged tails. Of the 119675 transitions, 117204 are represented by repeated sweeps and 2471 by primitive blocks. 1127 actions in 47 groups, maximum repetition 148. Generated [Lean certificate](../agent1-multiparent-cut/Raw133E0RE0LFFinite.lean) uses existing PackedAction122 soundness and Run0LastHole; the source gate is pending. Reproduce with `node generate_zero_lf_finite.cjs > /tmp/Raw133E0RE0LFFinite.lean`. Discovery is not trusted by Lean. The former third residual is now classified at candidate level; the full six-hole parent still needs a source-accepted cut.
