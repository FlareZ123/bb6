# Paired-gap family: exact one-separator boundary carry

## Scope and status

Continuation of [PairedGapSweep.lean](PairedGapSweep.lean) (f0e073e5a33666d4e69d825fb226f36f984e0654). This gives a new counted half-tape macro, with a direct inductive mathematical derivation, for **all lengths** and the three E0 variants H262 (1RA), H289 (1LB), H171 (1RD). By the existing mirror conjugacy it also applies to the reflected boundary in H260, H280, H465, respectively. It is not a blank-orbit nonhalting proof or a Cover; formal compilation of the new result is pending. No global decrement.

## Definitions

Use literal transitions from PairedGapSweep.lean and nearest-first words. A right exit starts on cell 0 with finite left half including cell 0, and stops on first arrival at cell +1. It must not read or write the opposite tail. Write E(q,w)=(n,p,u) when this exit takes n ordinary moves, returns in state p, and leaves left half u (including the old cell 0). Implicit exterior cells are zero. Here X=01 and concatenation is written by juxtaposition.

For the literal table entry q,b -> p,w,d, if d=R, the exit is immediate, with the old scanned cell overwritten. If d=L, first execute the entry, compute the right exit E(p,tail), returning in state s with output y, and then E(s,w y). The count is 1 plus the two counts. This composition is exact because an excursion never touches the opposite tail before returning. It applies for arbitrary opposite tails, not merely the blank tail used in simulation.

## All-length carry theorem

For every k>=0 and every variant,

* E(B,X^k)=(4k+3,C,X^(k+1)).
* E(C,1X^k)=(4k+5,A,1X^(k+1)).

Proof: for the first formula k=0, B0,L to C0,R; the three transitions are B0 1LC, C0 1RA, A1 0RC. This yields X and exits right. For k+1, B0 and C1 move left to B on X^k. By induction the result is C on the written 0 with left tail X^(k+1); C0 moves right to A, writing 1. A1 then moves right to C, writing 0. Thus the count increases by four and the output gains X. For the second formula, C1 moves left to B on X^k, invokes the first formula, then C0 moves right to A, writing 1. Its cost is 1+(4k+3)+1.

Define E(B,X^k 1)=(c_k,q_k,1X^m_k). The exact base (c_0,q_0,m_0) is (5,A,1), (17,A,3), (5,B,1) for RA, LB, RD respectively. Direct traces of E(B,1) give these bases, independent of the opposite tail.

The recurrence, valid for every k, is:

* If q_k=A: (c_(k+1),q_(k+1),m_(k+1))=(c_k+6,B,m_k+1).
* If q_k=B: (c_(k+1),q_(k+1),m_(k+1))=(c_k+8m_k+22,A,m_k+3).

Indeed B0,C1 move left into B on X^k 1, writing the return word 01 (in the order it will be consumed). If the inner exit returns A with left half 1X^m, A0 writes 1 and moves right to B. The remaining half is now 111X^m at B1. B1,D1,A0 execute a three-step exit, producing 1X^(m+1) and B. Total extra cost 2+1+3. If it returns B, reading the first 0 gives B on X^(m+1), so the first alternating lemma yields C and X^(m+2) at cost 4m+7. Reading the remaining 1 gives C on 1X^(m+2), whose alternating lemma yields A and 1X^(m+3), cost 4m+13. Total extra cost 2+4m+7+4m+13.

Solving the recurrence yields the following exact counts and output parameters:

| E0 | k parity | exit state | m_k | c_k |
|---|---|---|---:|---:|
| RA | even | A | 2k+1 | 4k²+14k+5 |
| RA | odd | B | 2k | 4k²+6k+1 |
| LB | even | A | 2k+3 | 4k²+22k+17 |
| LB | odd | B | 2k+2 | 4k²+14k+5 |
| RD | even | B | 2k+1 | 4k²+10k+5 |
| RD | odd | A | 2k+2 | 4k²+18k+13 |

The formulas follow by substitution into the two recurrence branches and the bases. No finite-horizon assumption.

A useful corollary: E(C,1X^k1) first executes C1 to B, invokes the carry, then reads the written zero. If q_k=A, it returns B with left half 11X^m_k at cost c_k+2. If q_k=B, it returns C with X^(m_k+2) at cost c_k+4m_k+8.

The latter covers the previously obstructing RA right exit C on 10101011: k=3, c_k=55, m_k=6, q_k=B, hence 87 moves, C, X^8. This is a general macro rather than a bounded primitive replay.

## Candidate global invariant and missing proof

For a B0 section with blank right half, define U as the nonempty canonical words starting and ending in 1 and avoiding 00, 111, 11011. Candidate V is U together with words 100u where u is in U and starts 10101 (at least two alternating X tokens before its first double 1). The checker enumerates all such token words through 13 tokens and tests both half-tape sweeps, ending at B0 (normalizing the boundary state when necessary). In the tested set of 3565 words per variant, no halt and no output outside V occurred. These are finite observations only; in particular permitting arbitrary 100u is false (1001011 reaches the missing F1 instruction). The earlier finite prefix/saturated-pattern abstraction proved the left pass safe but overapproximated right-pass exits, e.g. the 87-step macro above; it did not establish inductiveness.

Next mathematical target is the analogous right-exit carry with an arbitrary suffix and multiple separators, and then exact inductive closure of V or a corrected grammar under the full counted sweep. The one-separator macro alone is insufficient to decide any of the six authentic blank orbits. Keep the distinction between original literal simulation and an imported proof of arbitrary-length transport.
