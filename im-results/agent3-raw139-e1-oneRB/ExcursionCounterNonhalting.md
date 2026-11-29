# Three exact nonhalting leaves via a two-cell excursion counter

**Status:** mathematical proof by finite local traces and simultaneous strong induction, not yet a Lean kernel-accepted Cover. This closes the ordinary blank-start nonhalting question on three of the four formerly open C1=5 one-hole tables in the E1=1RB child of Raw139. The remaining C1=5 table and other C1 branches remain open. This is a local result, not a Canonical37 removal or BB(6) determination.

## Literal machines and conventions

In A0,A1,...,F0,F1 order, with code 4q+2w+d for next state q (A=0,...,F=5), written symbol w, and direction d (0=L,1=R), code 24 is the only undefined transition. The three tables are

- M1: [7,12,11,14,14,5,0,16,20,7,24,13]
- M2: [7,12,11,14,14,5,0,16,20,7,24,7]
- M3: [7,12,11,14,14,5,0,16,22,7,24,15]

The sole hole is F0. We prove it is never queried, so all 25 completions of each one-hole table have nonhalting blank-start behavior. These are the three code-5 residuals with hole index 10 listed in the parent dossier.

Partition the tape into adjacent two-cell blocks, starting at the initial head and extending right. Encode 00,10,01,11 by 0,1,2,3 respectively (left bit least significant). A right-entry excursion R_q(w) starts on the rightmost cell of a nonempty finite block word w in state q, and runs until the first exit from that word. A left-entry excursion L_q(w) starts on its leftmost cell. An exit is denoted (direction,state,new word). Every stated excursion has positive finite time, no undefined query, and changes no tape cell outside its word. Thus excursions can be used on a suffix of a larger word without inspecting or changing the prefix, and glued exactly at a common cell boundary. These properties follow directly from the finite interval definition; in the inductive argument, every invocation has a proved finite exit and the indicated boundary.

## Finite local rules

The following table lists the exact common input/output behavior of all three machines. Each row is a finite primitive trace (at most 13 steps). The companion check-excursion-counter.cjs checks all rows separately for each literal table, including the no-hole and first-exit conditions. Distinct variants may take different numbers of steps. The paper proof only needs finite positive times.

| Entry | Word | Exit | New word |
|---|---|---|---|
| R_D | 3 | R,C | 3 |
| R_D | b2, b=2,3 | R,B | b1 |
| R_D | 1 | L,D | 0 |
| R_A | 2 | L,A | 0 |
| R_A | 3 | L,E | 0 |
| R_E | 1 | R,C | 3 |
| R_E | b, b=2,3 | R,B | b |
| L_B | 0 | L,E | 2 |
| L_B | 1 | L,D | 1 |
| L_B | 2 | R,B | 1 |
| L_C | 0 | L,D | 1 |
| L_C | 1 | R,C | 2 |
| L_C | 2 | L,D | 3 |
| L_C | 3 | L,A | 2 |
| R_A | 13 | R,C | 32 |
| R_A | b3, b=2,3 | R,B | b1 |

Here the symbol R in an exit means the first cell immediately to the right, not that the final primitive transition was in some particular state before moving. All output symbols are block codes, not binary tape strings.

## Mutually inductive excursion theorems

Write P_m=3 2^(m-1), m>=1. Superscripts are repetitions of a block. Two statements hold, uniformly in an arbitrary inert tape prefix and suffix:

**D(m,j)** (m>=1,j>=0): right-entry D on P_m 1^j exits right and
- if m>=2, returns B with P_(m-1) 1^(j+1);
- if m=1, returns C with P_(j+1).

**A(b,k)** (b=1,2,3,k>=0): right-entry A on b 3 2^k exits right and
- if b=2 or 3, returns B with b 1^(k+1);
- if b=1, returns C with 3 2^(k+1).

In particular, if D(m,j) is established for all m+j=N, applying D to P_N repeatedly produces N-1 B exits (moving the defect left), then a C exit restoring exactly P_N. Call this the **D-cycle of length N**. The caller can restart D after each B exit; this is a finite sequence of N excursions, not a claim that an excursion continues after its exit.

We prove both statements by strong induction on active word length n, measured in blocks: n=m+j for D, n=k+2 for A. All calls below either use local rules, or a D/A statement on a strictly shorter active word. In particular a D-cycle on N<n is available from the induction hypothesis. No assertion is made about the unproved general behavior of arbitrary words.

### Common recovery subroutine

Suppose an active outer block is 2, with the head just to its left in A, and the prefix immediately to its left is V 1^r 3 2^s, r,s>=0, where V is nonempty and ends in 2 or 3. The remaining blocks to the left of V are arbitrary. Assume A(b,k) for all suffix calls below and D-cycles for the indicated shorter words. Then the first exit to the right of the outer block is in B with tape V 1^(r+s+2).

Indeed:
- If r>0, apply A(1,s) to the final 1 3 2^s, returning C with V 1^(r-1) 3 2^(s+1). C enters the outer 2 from the left, changes it to 3, and enters D to its left. Apply the D-cycle on the final P_(s+2), which is wholly inside the prefix. After each B return the outer block is 3: its left-entry B transition on the first bit 1 immediately moves left in D, leaving both bits 1 (B1=1LD). After the final C return, L_C(3) changes the outer block back to 2 and reenters A to its left. This decreases r by one and increases s by one.
- If r=0, A(b,s) on the final block of V followed by 3 2^s (b is that last block) returns B and transforms the prefix to V 1^(s+1). L_B(2) exits right B and changes the outer block to 1.
Hence the routine terminates by decreasing r. The A suffix lengths are at most r+s+2; the D-cycle lengths at most r+s+1. These upper bounds refer to the *initial* r,s. The outer block and the rest of the prefix are not part of those shorter calls.

### Induction for D

If j=0 and m=1, use R_D(3). If j=0 and m>=2, apply the two-block R_D(b2) rule on the final two blocks, with b=2 or 3; this touches no earlier block. Both are direct local traces.

Let j>=1, and isolate the final 1 as the outer block. R_D(1) changes it to 0 and enters D on the shorter prefix P_m 1^(j-1).

If m=1, the shorter D statement returns C with P_j. L_C(0) changes the outer block to 1 and enters D on P_j. Run its length-j D-cycle. After each B return L_B(1) reenters D unchanged; the final C return uses L_C(1), yielding a right C exit with P_j 2=P_(j+1).

If m>=2, the shorter D statement returns B with V 1^j, V=P_(m-1). L_B(0) changes the outer block to 2 and enters E on the prefix. R_E(1) changes its final block to 3, returning C; L_C(2) changes the outer block to 3 and enters D. R_D(3) returns C unchanged, then L_C(3) changes the outer block back to 2 and enters A. Now the recovery routine applies with r=j-1,s=0,V=P_(m-1). It returns right B with V 1^(j+1), as desired. Its A calls have active length at most j+1<n=m+j and D-cycles length at most j<n. Thus all invoked induction hypotheses are legal.

### Induction for A

If k=0, use the two-block R_A(b3) local rules.

Let k>=1, isolate the final 2. R_A(2) changes it to 0 and enters A on the shorter prefix b 3 2^(k-1). If b=1, the shorter A statement returns C with P_(k+1)=3 2^k. L_C(0) changes the outer block to 1 and enters D. Its length-(k+1) D-cycle is available by strong induction; each B return uses L_B(1) to restart D, and the final C return uses L_C(1) to exit right C with 3 2^(k+1).

If b=2 or 3, the shorter A statement returns B with b 1^k. L_B(0), R_E(1), L_C(2), R_D(3), L_C(3) give precisely the recovery entry with V=b,r=k-1,s=0. That routine returns right B with b 1^(k+1). Its A calls have length at most k+1<n=k+2, and D-cycles length at most k<n.

This proves both families for every active length, since the subroutine has a finite decreasing-r measure and every nested nonlocal call strictly decreases active length. It also proves that none of these excursions ever executes F0.

## Authentic blank-root nonhalting

The first two primitive transitions are A0=1RB and B0=1RC, producing P_1=3 at cells 0,1, with C scanning the blank immediately to its right. All other cells remain blank.

For every N>=1, from P_N with C scanning the first blank on its right, C0=1LD writes a 1 there and enters D on P_N. Apply the D-cycle of length N. On each B exit, B1=1LD preserves the scanned 1 and restarts D. The final C exit restores exactly P_N and scans that same 1. C1=0RB then clears it and moves right B; B0=1RC writes 1 and moves right C. The appended block is therefore 01 (code 2), producing P_(N+1) with C scanning the next blank. No step visits the tape left of cell 0, and no F0 query occurs in the finite positive-time chain between consecutive checkpoints.

Induction yields arbitrarily many finite, positive-time original-machine steps without any halt query, hence nonhalting of each authentic blank orbit. It also gives unbounded rightward tape growth. Any completion of the one missing F0 cell follows exactly this orbit by deterministic transition agreement, regardless of that completion's value. This is an unconditional mathematical all-completions nonhalting statement for the three cylinders, not just a finite observed trajectory. For a source-certified weighted Cover, formalize finite excursion soundness, composition and the above strong induction in the repository's original Lean semantics; no computation over long raw trajectories is necessary.

## Reproduction and limits

Run node check-excursion-counter.cjs in this directory. The finite local table was checked in the JavaScript runtime against all three exact tables; the additional B-on-3 restart is checked as a local rule. The induction is a paper proof. No Lean compiler was available in this invocation (local container ClientError and Python TooManyActiveSessionsError). The script is not an acceptance oracle and has not been run through local Node here. The other code-5 leaf [7,20,11,2,14,5,24,16,1,7,12,0] and code-9/code-22 leaves are not covered. The exact source checker and residual parent join remain required. Do not turn three leaf decisions into a full Raw139 parent claim.
