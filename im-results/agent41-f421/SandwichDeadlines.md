# Indexed paired guards for both F421 barrier-sandwich sweeps

**Status:** exact conditional arithmetic reductions of the word identities in [SandwichRecurrence.md](SandwichRecurrence.md), including exact paired endpoints and a new whole-second-sweep invariant. The authentic astronomical near list remains symbolic. These are paper proofs, not new Lean-accepted original-machine theorems; no F421 verdict or global Cover follows. The index removes the dependence on sweep duration for a *given finite initial prefix*, but full endpoints still enumerate births.

## 1. First sweep: two threshold profiles

Work in far-to-near order after the zero-barrier restoration, with all marked near rows, leaders (1, 2^n), q_i >= 2^i+1, and a protected farthest row. Middle and opaque-suffix budgets are those of SandwichRecurrence. A marked drain uses a threshold T=2h+1. On a retained row its update is T'=2T+1; on an odd terminal p<=T it is T'=T+p+1. To retain a positive clear P of at least two, require p>=T+2.

For a fixed row in one first-sweep round, let U=T_1+1 and V=T_2+1 be the even thresholds at that row in the two drains; the second threshold is computed only through the earlier rows surviving the first drain. Let L=2^r where r counts earlier rows surviving both drains, and S=2^i where i counts earlier rows alive at the start of this round. Initially U=V=2, L=S=1.

* Full survival is equivalent to p>=U+V+1: the second marked P is p-U, its clear residual is p-U-V+1. The restoration adds L-1, giving p'=p-W, W=U+V-L. The profile after this row is (2U,2V,2L,2S).
* For an odd p failing full survival, p<=U-1 deletes in drain 1, with U'=U+p+1; otherwise p-U is positive odd and deletes in drain 2, with U'=2U, V'=V+p-U+1. In either deletion L is unchanged and S doubles.
* An even nonfarthest p failing full survival either terminates illegally at an even P or leaves a clear residual of one (the closed crossing guard fails). A surviving nonfarthest row retains its parity because L is even. The farthest row is separately required to survive, losing exactly 3 per round; p_0>=3K+2 suffices for K rounds. Its protected-policy failure is not necessarily a failure of every possible source continuation.
* All new births are odd: p_birth=U_end+V_end+L_end-1. Indeed the two final drain leaders are A_1=U_end-1 and A_2=U_end+V_end-1, and restoration adds L_end to A_2. (U_end,V_end are after all old rows.)

Here U,V>=2L, since each earlier full survivor doubles both and deletions never decrease them. Thus W>=3L. For surviving rows the Q gain excluding merged ghost credit is (U+V)/2-L>=L, from the two hit counts and restoration. For either deletion the sum of its hits is (p+1)/2 (for drain 2 add U/2 and (p-U+1)/2). Its augmented Q credit moves to the next surviving row or birth. All clear residuals used by the crossings are >=2. Each retained row's Q remains >= its new scale+1, because its old Q was at least its old scale+1, and the gain is nonnegative. The new birth Q, excluding trailing ghosts, is

    q_birth = S_end+(U_end+V_end)/2-1-L_end >= 2L_end-1 >= L_end+1.

This follows from b=2^n=S_end, both drain hit totals (U_end/2-1 and V_end/2-1), the intervening carry's +1 and restoration's -L_end. The restored leaders are (1,2L_end). In the strict swapped drain the next clear Q dominates the required positional P scale, and its final leading Q is at least 2L_end; hence the P-only conditions above imply the other required restoration guards.

Initial restore is also prefix-local: a single drain with U=2, L=1 deletes an odd p<=U-1 (U+=p+1); otherwise it requires p-U+1>=2 and emits P=p-U+L, then doubles U,L. Farthest survival is required. With original q_i>=2^i+1, odd a and b>=3*2^n, the full restore is strict under these P guards, and appends the odd birth a+U_end-2+L_end. A prefix containing all even original P rows is sufficient: the remaining odd rows and all births are safe, and no later row changes an earlier row's deadline. At the end of K rounds, apply the same one-drain P guard to the surviving tracked prefix to certify the extra drain at the turn. All later rows are still odd. This is stronger than treating a sufficient magnitude failure as an actual obstruction.

## 2. Exact first-sweep index and paired ancestry

For a fixed row with initial P at birth b, previously inserted earlier rows determine piecewise-constant U,V,L,S profiles for rounds t>b. Full survival through t requires every prefix inequality

    sum_{b<s<=t} W_s + L_t + 1 <= P.

It is not necessary to assume the left side is monotone. For a profile block store sum W and max over its nonempty prefixes of (prefix sum W + current L). Concatenation X,Y has sum S_X+S_Y and max max(M_X,S_X+M_Y); a constant interval of length k has max kW+L. A common doubling of all four fields doubles both aggregates. Search the first violating block, then solve its linear inequality exactly. A row changes the profile by a range doubling on its surviving interval and one point update on legal deletion. On an even or protected failure truncate the safe cap, and continue inserting later rows only up to the cap: this locates the earliest failure *cycle*, not the first literal source return when several rows fail in the same cycle.

At each surviving round a row's individual Q gain is (W-L)/2; at its death add (p_death+1)/2, with no subsequent charge. Thus cumulative Q can be obtained from the same interval index by storing sum L. Give each initial row its initial q and each birth its base q_birth in section 1. Add its survival/death charges. A surviving output row carries the sum of these contributions over the contiguous ancestry interval since the previous survivor. This partitions all birth IDs, with deleted rows merging rightwards. The exact paired endpoint follows without repeatedly evolving Q.

The farthest row's Q increases exactly one each round. The index implements both guard-only fixed-prefix and fully paired modes. The full mode must insert all births; a prefix guard does not supply their endpoint. In failure mode previously stored endpoint values may have been computed at an older larger cap and must not be used; only the final failure/cap is valid. These are arithmetic-operation bounds, not bit-complexity bounds.

## 3. Turn: strict P is automatic

Suppose K first-sweep rounds and the extra turn drain are safe, with farthest survival. Let C be its positive clear near list, m=|C|, L=2^m, A,D the drain leaders. Each C_j has P>=2, Q>=2*2^j+1; D>=2L-1. The crossed J has P=C_j.Q for j<m and P=D at j=m, with Q=0 at rank zero and Q=C_(j-1).P-1 thereafter. All its first m rows survive full positional visits; its last row either deletes at the exact cap D=2L-1 or survives with residual >=2 (if old n>m, D>=3L-1). The latter inequality follows from old b=2^n and at least L-1 hits; if n=m there were no deletions and D=2L-1 exactly.

After the short-Q restoration the new marked near list has b'=4L, width m or m+1, and **P_j>=2*2^j+1, Q_j>=1**. For j<m, Q_j=C_j.Q-2*2^j, P_j=C_j.P+2*2^j-1 except for the last existing row when J_m deletes. In that case its P becomes A+2L+C_(m-1).P-1+L, which is larger than needed. If J_m survives, the additional row is (A+2L,D-2L). The farthest Q becomes its pre-turn value minus one. Since initial farthest Q>=2 and each first sweep adds one, it is now >=K+1. In particular the farthest row is automatically protected throughout the entire second sweep. This turn theorem does not follow from the first K-round test alone; check the extra drain.

## 4. Twisted second sweep: strict P, Q-only safety

At the second sweep start assume n>0, a=1, b even and b>=2^(n+1), and P_i>=2*2^i+1, Q_i>=1. Require the farthest row to survive. The first drain now always retains every row, with clear P_i=P_i-2s_i+1, Q_i=Q_i+s_i for s_i=2^i, and leaders (2^(n+1)-1, b+2^n-1). Its crossed J has P_i=Q_i+s_i, Q_0=0, Q_i=P_(i-1)-s_i for 1<=i<=n. The final J row has P_n=b+2^n-1.

In the second drain let V=T+1 initially 2, S=2^i initially 1. At each old row i<n:

* If Q_i+S>=V+1, retain it, Q_i'=Q_i+S-V, and double both V,S.
* Otherwise an odd nonfarthest Q_i deletes legally (S even), updating V+=Q_i+S+1 and S*=2. If Q_i is even, Q_i+S<V is an even terminal; equality gives a clear residual of one and therefore an output Q of zero. The latter is a failure of the closed positive-Q guard, not necessarily an illegal current return.
* The farthest must have Q_0>=2; it loses one. The final J_n always survives: V<=2S by induction, so q_birth=b+S-1-V>=S-1>=1, odd. The new leader is b'=2V (V just before J_n), at least 2^(new width+1), because each survivor doubles V.

The second drain's clear Q of J_0 is 1, and of every other surviving J is >=2 (old J_i.Q>=1, hits>=1). Its positive residuals are >=2. For two consecutive surviving indices i<j of J, the new P attached to i is the sum of Q_i contributions of J_{i+1} through J_j, including merged ghosts. Each old P_h-2s_h>=1, h=i,...,j-1. The hit at the next survivor j is at least twice the positional scale of the output row attached to i (there are already that many earlier survivors). Thus the new P is >=2 times its new scale+1. For the last birth the new P is 2S+V-1, also at least twice its new scale+1. Hence strict P persists under every successful Q-only step; no independent P guard remains.

Every nonfarthest Q preserves its parity while alive. In particular **all odd initial Q rows and all births are safe regardless of their magnitude**. The protected farthest and even-Q rows are the only possible failures. A simple uniform sufficient condition is Q_i>=K*s_i+1 for the farthest and all even Q rows: each successful update loses at most s_i (V<=2s_i), and rank never increases, so the same condition with K-1 holds. Odd Q rows may legally delete even when Q+1 is not scale-divisible. If Q+1 is scale-divisible and D2 uses full visits, this specializes to the simple lifetime recurrence with backward merges of P; it is not necessary to impose normalization.

An additional useful consequence of section 2: every row already present at the start of the first sweep that survives its K rounds and the turn is protected for the second sweep. Its Q starts >=old scale+1, gains at least its current scale in every first round, and rank never increases, so pre-turn Q >=(K+1)*current scale+1. The turn adds at least its new scale in the drain, then subtracts twice that scale, leaving >=K*new scale+1. Therefore only first-sweep births (at most K) that survive the turn, plus a possible turn birth, require new even-Q analysis. This does not materialize those K births when K is astronomical.

## 5. Exact second-sweep deadline and boundary ledger

For a fixed row after its birth, earlier rows determine V_t,S_t and loss W_t=V_t-S_t, which can be negative. Full survival through every round t is equivalent to every prefix sum W <= q_birth-1. Store sum W, maximum nonempty prefix sum, and the sum of the nonnegative deficit delta_t=2S_t-V_t. Concatenation uses the usual max-prefix monoid; for a constant interval length k the max is kW if W>=0 and W if W<0. A common doubling doubles all three aggregates. Insert earlier rows by range doubling, legal-death point update, or cap truncation just as before. Since all later births are odd and cannot affect earlier rows, initial-prefix guard mode certifies all K rounds without inserting any births if it contains every even Q row. It is exact for the closed strict-P/positive-Q guard with protected farthest.

The P endpoint also has a prefix-ledger formula. For old row i let C_i=sum_{h<i} P_h, and define delta_i=2s_i-V_i. For consecutive surviving J indices i<j the output P attached to i is

    sum_{i<=h<j} P_h + delta_i - delta_j.

Indeed its hit contribution sums (V_(k+1)-V_k)/2 from k=i+1 through j. Since both endpoints survive, that sum equals V_j-V_i. The old positional subtractions sum 2(s_j-s_i). This telescopes to the displayed equation. Because delta_0=0, each surviving boundary has new prefix credit C_i'=C_i-delta_i, independently of later rows. The new birth boundary credit is C_total-delta_n, and the new total is C_total+2V_n-1. These identities include arbitrary partial odd-terminal deletions, not only full visits.

Store a birth boundary's initial C, then subtract its accumulated delta during survival using the interval aggregate. For a full endpoint, adjacent surviving boundary credits yield all P rows by differences; the final row uses the current total. The new Q is b+S-1-V, its boundary credit C_total-2S+V, and total P increases by 2V-1 at every round. No repeated paired-list evolution is needed. After K successful rounds strict P and positive Q make the final drain safe, so the original final double bridge can be used with the affine middle endpoint in SandwichRecurrence.

## 6. Implementation and evidence

[sandwich_deadline_index.js](sandwich_deadline_index.js) and [sandwich_dual_index.js](sandwich_dual_index.js) use deterministic-seeded randomized interval treaps. Each row introduces at most a birth, death and post-death breakpoint; common range doubling and subtree aggregates support expected O(m log m) arbitrary-precision operations for m inserted rows, independent of K as an iteration count. This is expected under balanced/random priorities, not a worst-case bit-complexity guarantee; full paired mode enumerates births and is not an astronomical endpoint evaluator.

Run node sandwich_deadline_index.js, node sandwich_dual_index.js, and node sandwich_index_integration.js. Evidence:
- First index: 2400 direct scalar comparisons (2329 safe, 71 failed), 43576 exact deletion records, 10000 separate-drain comparisons. A synthetic 8215-bit horizon with a fixed four-row prefix took 16 node visits.
- Dual index: 1800 comparisons (706 safe, 1094 failed), 12832 final rows, 15763 deaths. Guard-only and full mode agree. A synthetic 8215-bit horizon with three fixed rows took 9 visits.
- Integrated comparison against the existing word-derived arithmetic: 160 first-sweep cases, 1966 first rounds and 1878 second rounds; 151 complete second endpoints, 9 exact closed-guard failures. Both P and Q, leaders and the turn agree. For the original constructed sandwich family n=2..13, indexed paired endpoints plus the existing turn/final-bridge identities complete n=2,3,4,5,6,7,11,12 without replaying either middle sweep. They recover the same first failure cycles for n=8,9 (second round 18 zero-based, even-terminal row 57), n=10 (first round 168), n=13 (first round 5). No full primitive clock is computed by the index; the final bridge's local clock is not the cumulative sweep clock.
- For the constructed nested B=256 gadget, node sandwich_index_integration.js analog 4096 checks smaller *scaled horizons* t=2^k using the same near seed and K=t-1; these are not the authentic 2^57 sweep. The exact first guard succeeds at t=2,8,16,32,64,512; first failures at t=4,128,256,1024,2048,4096 occur at cycles 3,127,84,3,15,7 respectively (one-based). At t=32 one even row fails the previous sufficient magnitude test yet the exact index passes. Hence the coarse bound was genuinely conservative, but not all of its failures are removable by sharper accounting.

The outstanding mathematical input is still a compressed description of the near birth/deletion or ancestry sequence at the authentic horizon. The new indices handle a fixed finite prefix and all odd suffix births for *safety*, and remove the need for coupled Q/P replay when a complete finite endpoint is feasible. They neither supply the astronomical initial prefix nor imply every guard failure recovers. Next: use the exact birth/death and credit interfaces for symbolic recent-tail/ancestry localization or analyze the first actual exceptional event, not another enlarged scalar replay. No new kernel compilation was performed because local container/Python returned ClientError before execution.
