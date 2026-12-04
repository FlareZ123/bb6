# H361 / H009 / H241: counted ordinary sweep on alternating-run words

Status: exact counted safe returns on restricted section languages, plus a **concrete prepared F1-reaching carry** refuting universal safety over the original exponent-vector language. The [terminal gateway](CarryGateway.md) is a 158-step arbitrary-tail identity; its long prepared entry is independently primitive-replayed. None of the three authentic blank roots is decided; no weighted Cover or original-source kernel acceptance is claimed. The common reduction and root seeds are from upstream.

## Follow-on results

- [CarryGateway.md](CarryGateway.md): exact prepared halt after 1,431,347 defined transitions, internal double-zero defect and interior-one repair, plus the 158-step arbitrary-tail terminal gateway. This is a genuine counterexample to unrestricted carry safety, not a blank-root verdict.

- [RecursiveFrontier.md](RecursiveFrontier.md): exact recursive one-cell right-exit model, ordinary/carry branches, even packet bulk laws.
- [PacketArithmetic.md](PacketArithmetic.md): all six sufficient-capacity B/C/D parity cases.
- [PacketConservation.md](PacketConservation.md): conservation law, mixed-packet cumulative exact clock and single-pass algorithm; prepared counterexamples to overbroad carry-mode invariants.
- `counted-frontier.js` and `batch-run.json`: reproducible 351 primitive comparisons and finite authentic-root prefixes. No unconditional verdict.

## Machine and scope

Canonical table (H361):
`1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---`.
H009 is the reflection of this table with canonical-to-literal state map
[A,B,C,D,E,F] -> [E,A,B,C,D,F]; H241 is the reflection with map
[C,D,E,A,B,F]. Thus their blank runs are the canonical blank runs from B and D,
respectively. This preserves primitive step counts and the F1 hole, not the
blank starting state. No merger of their authentic orbits is assumed.

Pinned upstream files:
- [H361](https://github.com/google-deepmind/cryptids/blob/7089d0339824ea5ef3df38819ebb4bf93b18fb56/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LAHHH.lean)
- [H009](https://github.com/google-deepmind/cryptids/blob/6956fc57fe2e381f16b668471b138e89271cbf92/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0REHHH.lean)
- [H241](https://github.com/google-deepmind/cryptids/blob/7089d0339824ea5ef3df38819ebb4bf93b18fb56/BusyBeaver/BB6/Accelerations/StackReduction/M_1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RCHHH.lean)

Use configurations (state, scanned bit, L, R), with both words written
head-nearest first, implicit infinite zeros beyond each. Define
W(a_0,...,a_m) = concatenation of 1(01)^{a_i}.
Define S(a) = (B,0,W(a),epsilon). This describes actual sections in all three
blank orbits.

## Exact theorem

Let a=a_0 >= 3, and all interior a_i >= 2 (1 <= i < m).
The following returns are safe, do not query F1, and have exact ordinary
transition counts:

1. m=0:
   S(a) -> S(5,a-3), cost 33+4a.
2. m>=1, a_m>=2:
   S(a,a_1,...,a_m) -> S(5,a-1,a_1,...,a_{m-1},a_m-2),
   cost 33+4a+sum_{i=1}^m(18+4a_i).
3. m>=1, a_m=1:
   S(a,a_1,...,a_{m-1},1) -> S(5,a-1,a_1,...,a_{m-1}),
   cost 55+4a+sum_{i=1}^{m-1}(18+4a_i).

In particular, for first coordinate 5 and last coordinate 2k, k ordinary
returns replace that last run by 0 while inserting k new interior 4s
immediately after the first coordinate. If the last coordinate is 2k+1,
k ordinary returns followed by the terminal-one return delete it, leaving
k+1 new interior 4s before the original interior list. Their total clock is
the sum of the above affine per-return costs; ordinary sweeps are compressible
without a simulation cutoff.

## Proof by framed finite macros

Write X,Y for arbitrary untouched words, x for the first bit beyond a
specified block. In the following, X/Y never supply a read before the
stated endpoint. For leftward macros the endpoint scans x, and the remaining
left tail is untouched. An empty stack is implicit zero. All strings are
literal binary strings; concatenation is implicit.

Leftward primitives:

- (B,0,1010101 x X,epsilon) -> (E,x,X,001100101) in 16.
- (E,1,0101 x X,Y) -> (E,x,X,00110 Y) in 5.
- (E,0,1 x X,Y) -> (E,x,X,01 Y) in 2.
- (E,1,01 x X,Y) -> (F,x,X,110 Y) in 3.
- (E,1,x X,Y) -> (C,x,X,0 Y) in 1.

Each follows directly from the 12-slot table, checking at most 16 ordinary
transitions. The first uses only blank cells on the right, and reads no x
before the last transition. The two-transition rule pumps extra 01 pairs,
so the initial B-block takes 2a+10 and leaves
P(a)=(01)^{a-3}001100101; each following full E-block takes 2a_i+1 and
prepends Q(a_i)=(01)^{a_i-2}00110. In case 2 the leftward traversal ends
at (E,0,epsilon,Q(a_m)...Q(a_1)P(a)). In case 1 it ends at
(E,0,epsilon,P(a)). In case 3 the last block takes 3 and the endpoint
is (F,0,epsilon,110 Q(a_{m-1})...Q(a_1)P(a)).
For the unresolved terminal-zero branch the same framed proof reaches
(C,0,epsilon,0 Q(a_{m-1})...Q(a_1)P(a)), at exact leftward cost
2a+11+sum_{i=1}^{m-1}(2a_i+1).

Rightward primitives:

- (E,0,epsilon,0 X) -> (A,0,01,X) in 3.
- (A,0,Y,1 x X) -> (A,x,01 Y,X) in 2.
- (A,0,Y,0110 X) -> (C,0,0000 Y,X) in 6.
- (C,0,000001 Y,0 X) -> (A,0,0101011 Y,X) in 15.
- (F,0,epsilon,1100 X) -> (A,0,010101,X) in 22.
- (A,0,Y,epsilon) -> (B,0,1 Y,epsilon) in 1.

For the third rule the scanned initial 0 plus the next three bits are
0011, and the endpoint scans the trailing 0. In the fourth rule only
five cells left of the original head and the first cell to its right
are visited; the final A0 is on that first right cell. These are exact
finite traces, not guessed transitions or crossing-history assumptions.

Combine the second, third and fourth rightward rules: starting in A0 with
L=01 Y and reading a packet (01)^k 00110 followed by a 0, where the
packet includes the scanned bit, reaches A0 on that following 0 with
L=01 [01011 (01)^k Y] at cost 2k+21. Thus each Q(a_i) costs
2a_i+17, and P(a) consists of the same packet for k=a-3 followed by
two 01 pairs. Each packet preserves the frame beyond the first bit of
the following packet.

For cases 1 and 2, the initial E0 rule costs 3 and sets Y=epsilon.
For case 3, the initial F0 rule costs 22 and sets Y=0101.
Process the Q packets from m toward 1, omitting Q(a_m) in case 3,
then P(a); consume its two final 01 pairs at cost 4, then the final
A0 rule at cost 1. Concatenating the explicitly written words produces
exactly the W outputs in the theorem. Adding leftward and rightward
costs gives the stated formulas. Since every finite rule avoids the
undefined F1, the compositions and all their finite iterations are safe.

## Authentic orbit evidence and remaining work

The supplied checker checks the finite framed macro bases (using an
opaque symbol which cannot be read as a tape bit), thousands of concrete
word instances, and the three authentic blank-origin seeds. The seeds
at canonical primitive times 23,36,25 for starting A,B,D respectively
are C0 with (L,R)=(00010101,empty), (0001010101,empty),
and (1,00101). Direct exact simulation identifies the ordinary sections:

- H361 enters S(5,28) at primitive time 1659.
- H009 enters S(5,4) at time 157, then S(5,4,2) at 244.
- H241 enters S(5,2) at time 107.

All eventually meet the terminal-zero case; these safe sweeps alone
cannot settle them. Large bursts from C0 at the left boundary are the
remaining bottleneck. The recursive and packet arithmetic linked above resolves ordinary capacity, while the concrete prepared halt shows that authentic-root exclusion of the terminal gateway (or its reachability) is essential. Do not equate finite prefixes or restricted safe returns with a complete holdout proof.
