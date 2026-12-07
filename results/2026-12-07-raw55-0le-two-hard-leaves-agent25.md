# Two additional Raw55 one-hole nonhalting theorems (0LE)

Both proofs are source-checked with Lean 4.36.0-rc2 and standard axioms only. They prove nonhalting for **every** compatible completion of the partial table, not a single sampled completion.

## X0LE_8_0LF/622: alternating packet growth

Literal table: `1RB---1RC0RB0RD0RA1LD0RE0LF0LE1LA1LE`.
Source: [Raw55X0LE0LF622.lean](../im-results/agent9-raw55-re/Raw55X0LE0LF622.lean); successful [gate 47763224677](https://github.com/FlareZ123/bb6/actions/runs/47763224677).

In the left-inclusive zipper convention, define the macroconfiguration A with empty left stack and right stack (10)^(k+2) 01 (01001)^k. Blank enters at k=0 after 11 moves. The right-going sweep has a paired-packet rule, with an even bridge of length 3 and odd bridge of length 14. The reverse sweep consumes the 01011 packets and 01 packets, returning to A with k increased by one. For k=2m the exact return time is 32m+25, for k=2m+1 it is 32m+43. Thus the two-return epoch has length 64m+68 and increases k by two. The proof uses arbitrary-list sweep lemmas, rotation of a repeated word and induction, rather than finite empirical extrapolation.

## X0LE_8_1LF/331: closed gap language

Literal table: `1RB1LA1RC1RF0RD---1LD0RE1LF0LE0RA0LE`.
Source: [Raw55X0LE1LF331.lean](../im-results/agent9-raw55-re/Raw55X0LE1LF331.lean); successful [gate 47763490784](https://github.com/FlareZ123/bb6/actions/runs/47763490784).

Write a right tape as successive gap tokens, each gap g represented by 1 followed by g zeros, ending with a sentinel 1. The proof's tokens are D=(2), U=(6,1,1), B=(12), C=(1,1,7), F=(1,1,1,1,1). A two-index inductive language permits terminal empty, two short gaps, or five short gaps; D and B can prefix unrestricted tails, U only a tail not starting with short gaps. C can prefix an unrestricted tail. F may precede D, U, B or the sentinel, with the analogous U restriction. This rules out the unsafe merging of adjacent short runs.

The checked recursive return operation maps empty to D end2, end2 to U empty, end5 to B end2, D s to D next(s), U s to D F s, B s to D C s, C s to U D s, F D s to B next(s), F U s to B F s, and F B s to B C s. The dependent type of each output encodes the preservation invariant. The scan induction establishes the corresponding return from A with arbitrary left suffix; each D wrapper adds 6 moves and each F D wrapper adds 36 moves. The finite base scan times are 14, 26 or 44 moves according to the token, followed by a 4-move left boundary return. Blank enters the end2 pattern after 12 steps. Every macroepoch is positive and remains in the inductive language, so the undefined C1 transition is never queried.

## Coverage significance

Each theorem discharges a previously unresolved eleven-defined-slot cylinder. The 331 proof resolves the sole hard leaf of frozen discovery 47760521124; parent-cover integration is Raw55XBatchI. For the 622 bank (47760474122), leaves 627,721,1114 remain. No global BB(6) equality follows from these local theorems alone.
