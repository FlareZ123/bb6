# Positive-barrier amplification removes the rank hypothesis

Exact conditional source-word result, extending [RankedBarrierRecovery.md](RankedBarrierRecovery.md). No new Lean acceptance or F421 decision.

Assume all marked P nonnegative, all Q>=1 except optional farthest Q=0 with positive P, and a>=1,b>=2. No initial rank-dependent Q or leader requirement. The same two-block two-crossing algorithm is legal and returns either a clear list, or a new marked near list with positive P,Q and a width-budgeted leader. Moreover if the nearest remaining zero barrier was initially positive, the new Q satisfies Q_i>=2*2^i+1, even from completely unscaled Q.

Proof: an initially marked nonfarthest positive row has Q>=1 and its first visit is a hit. It cannot obstruct an ordinary carry by a clear short Q: before any borrow Q>=2. A farthest initial Q=0 can only be hit once, as a terminal, after which no marks remain. Hence the maximal carry block stops with no marks, or the nearest remaining mark has P=0. In the latter case write k0 for the number of carries reaching that barrier. The barrier is never passed in the block, so k0 is its original P, an even integer (possibly zero).

For every surviving clear nearer row, originally marked, its incoming count v is odd and strictly less than its original P, its outgoing count is (v-1)/2, and its hit count is (v+1)/2. Any discarded clear ghost has incoming count at least its outgoing count. Consequently the j-th surviving row of C, counting from the barrier, has received at least (k0+1)*2^j hits. Its old Q>=1, hence

    C_j.q >= (k0+1)*2^j + 1
    k >= (k0+1)*2^m - 1
    D >= (k0+1)*2^m + 1.

The last inequality uses b>=2 and nonnegative ghost credit. Thus x>=k0+2 (also for m=0), and every crossed J_i.p>=2*(k0+1)*2^i+1. The second maximal block stops exactly at the nearest zero Q, or clears all J. No P exhaustion is possible. Its residual T_i.p>=2*k0*2^i+2. The odd E formulas in RankedBarrierRecovery remain legal and give new marked rows with

    L_i.p >= 1
    L_i.q >= k0*2^i + 1
    b' >= 2^|L|.

For full crossing, the new farthest Q is x-1>=k0+1; the later Q are T_(i-1).p-1. For short crossing, each row at old index i moves to rank i-z, so its Q bound is even stronger. With k0>=2 this recovers a genuine rank-scaled prefix from completely unscaled positive Q. Even k0=0 suffices for the weaker positive Q conclusion. The existing clock and endpoint formulas are unchanged.

## Application

This recovers every positive even-P exhaustion in the crossed near list J of the second sandwich sweep, without requiring the original Q scale hypothesis. It also recovers the first-sweep local parity failures. This is a local amplification theorem, not an all-time safety argument for the whole word. In particular the full-suspension separator Q can be zero when r=1, and arbitrary unscaled suffixes can later reach F1.

## Evidence

Independent local arithmetic tests covered 10,000 positive-P cases and 10,000 cases allowing initial zero barriers; a further 1,200 constructed cases were checked with the literal transition table whenever the exact clock was <=200,000: 529 clear, 623 full, 48 short; 1,174 exact primitive checks, maximum clock 199,104. See companion positive_barrier_amplification.py. No authentic root evaluation is claimed.
