# Packet conservation law and exact cumulative clock

For the sufficient-capacity B/C packet phase of [PacketArithmetic.md](PacketArithmetic.md),
write b=1 in B mode, b=0 in C mode, t=terminal exponent, S=sum of
the exponent vector, m=vector length minus one, and x>=2 for the
next Q packet. Assume at least two coordinates, all interior
exponents >=2, first >=3 in B or >=2 in C. The six-row packet
table reduces on these two modes to the following conservation laws:

    b' = b xor (x mod 2)
    f = x + b' - b
    t' = t - 2f
    S' = S + 2f
    m' = m + 1 + b' - b

In particular S+t is invariant, and m-b increases by exactly one
per packet. The adjusted capacity t+2b decreases by 2x.

For an arbitrary packet sequence x_0,...,x_(r-1), let b_i be
the mode before packet i, b_r the final mode, f_i=x_i+b_(i+1)-b_i,
K=sum f_i=sum x_i+b_r-b_0. All f_i>=1. Therefore the exact
necessary and sufficient condition for applying the entire
sufficient-capacity theorem (rather than a depleted-tail branch)
is t_0>=2K: each earlier cumulative depletion is smaller.
This does not assert that a depleted-tail branch halts, or that
the unaccelerated machine cannot process the full word.

The final terminal is t_0-2K, sum S_0+2K, length parameter
m_0+r+b_r-b_0. The output mode is determined solely by parity
of sum x_i. These identities are independent of interior values.

## Closed total clock

Set J=4S+18(m-b)+28. Substitution of f=x+b'-b in the four B/C
cost rows gives a single expression for the packet clock:

    cost_i = f_i J_i + 4 f_i^2 + 5 + 24 b_i + 20(b_(i+1)-b_i)
    J_(i+1) = J_i + 8 f_i + 18

Sum, using the identity
2 sum_(j<i) f_i f_j = K^2 - sum_i f_i^2. The exact total is

    K J_0 + 4 K^2 + 18 sum_i i f_i
       + 5r + 24 sum_i b_i + 20(b_r-b_0).

The capacity test and clock need only the input packet sequence
and initial S,m,t,b. They do not require inspecting the growing
output stack after each packet. This turns the previously
quadratic-in-vector-length normal packet sweep into a single
input scan plus one vector materialization, even for mixed odd
and even packets.

## Implementation and evidence

packetPrefix in counted-frontier.js consumes the maximal
sufficient-capacity prefix in reverse interior traversal.
It maintains the first exponent and a reversed list of new
coordinates, then appends the original untouched interior and
updated terminal. The checker adds 60 finite comparisons against
framed primitive exits, including capacity exhaustion, all-even,
all-odd and mixed sequences. Total 351 comparisons passed.

The currently measured authentic root prefixes have not been
extended by this optimization at the chosen macro-call cap:
root 0: 8842418764 steps, 32984 cells, Error: macro cap; root 1: 8483603774 steps, 8620 cells, Error: macro cap; root 3: 75155241 steps, 1575 cells, Error: macro cap.

## Remaining carry obstruction

Do not replace the exact carry by a nondeterministic mode-only
contract. A concrete prepared (not authentic reachable) C0/z3
carry on vector (25,13,14,15,11,0) returns C/z5 with vector
(48,279). Thus even the plausible universal return bound z<=4
is false. Prepared C/z4 on (16,6,10,13,0) returns C/z5 with
(207,86). Also a carry may return C/z4 with terminal zero:
C/z3 on (17,12,4,13,15,0) returns C/z4 (7,73,48,0).
Independent primitive framed replay confirms these three outcomes at
138819, 109837, and 18809 primitive transitions respectively. These
are prepared-state counterexamples, not actual-root nonhalting decisions. The invariant
needed to exclude the unsafe z>=7 encoding case must distinguish
continuation context and depleted-tail structure. The conservation
law above removes all nondepleted packet arithmetic from that
obligation; no weighted Cover or all-time conclusion is yet established.
