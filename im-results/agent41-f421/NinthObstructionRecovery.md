# Crossing the ninth-cycle obstruction: a short-Q gadget and complete far sweep

**Status:** exact conditional source-word construction for the odd-terminal case in [NinthCycleCriterion.md](NinthCycleCriterion.md). It crosses the specific obstruction, rather than counting it as a failure to decide F421. Arithmetic proof and BigInt implementation with independent compressed frontier checks; not yet a Lean-checked source theorem. The four event counts at the authentic tertiary endpoint are still unknown. No F421 verdict or unconditional BB(6) bound is claimed.

## 1. Input frame

All primary lists below are in far-to-near order, so their word is written in reverse order. Write (P=10,Q=01,Z=00). A row ((p,q,m)) has word (P^p Z^m Q^q), where (m=0,1). At the first odd-terminal failure of the ninth secondary cycle, let (F) be the old far rows preceding the weak row (W), and (B=2^{|F|}). The frame, at the beginning of that cycle, is

```
P^a Q^b clear(F,W,L) P^x Z P^y U
a=128B-1, b>=192B-1, x>=4, y>=3
P(F_i)=2*2^i or >=2*2^i+3
P(W)=2B-1
P(L)=[28B,8B,80B,96B,128B]
Q(row_i)>=2+2^i
```

The prefix shape follows from the failure criterion: all earlier rows were protected through eight cycles, and at cycle nine any preceding terminal deletion is full. The last five P values follow by factoring the initial zero birth and subsequent new births by (4B); the eight suffix updates are

```
[3] -> [2,4] -> [1,2,8] -> [4,16] -> [3,14,8]
    -> [2,12,4,16] -> [1,10,8,32] -> [8,4,24,32] -> [7,2,20,24,32].
```

There are no preceding prefix deletions during these eight updates. Thus (W) has residual (2B-1), precisely one less than the next even terminal threshold.

## 2. Carry through the zero-marked barrier

Use the primitive source identities in F421Regular, F421Odd, F421SecondaryWords and the saturated carry identities in [ArbitraryBarrier.md](ArbitraryBarrier.md), implemented in saturated_barrier.js. One ordinary carry has two even principal returns. First execute sFirst, marking every primary row, subtracting 1 from its P and changing leaders to (a+2,b+1). Its untouched farther word is (U_0=P^{x-1}QP^yU).

Put (k=64B-64). Execute (k-1) safe saturated carries, then one weak carry. The carry count propagated from the near end to W is (B-1); W's (2B-2) marked P visits leave an unmarked unit immediately before the final weak carry. That carry makes W a zero-P marked barrier. The exact endpoint is:

* all F rows clear, ((p_i,q_i)\mapsto(p_i-2^{i+1},q_i+2^i));
* W becomes (ZQ^r) where (r=q_W+B-1);
* the five near rows remain marked with P values ([24B+3,7,64B+15,64B+31,64B+63]).

Exactly 31 further carries clear the five near rows, with leaders (a_1=256B-65,b_1=b+64B-32) and

```
u=[24B+2,4,64B+8,64B+16,64B+32]
z_i=q(L_i)+2^i(2B-1).
```

Merge the clear zero-P ghosts in F into the adjacent Q runs, including into the barrier Q if nearest. Call the resulting positive far list (F_c) and barrier Q (r'). Thus (r'\ge q_W+B-1\ge2B+1). The source word at this point is (P^{a_1}Q^{b_1} clear((u,z)) ZQ^{r'} clear(F_c)U_0).

Crossing the clear barrier gives a marked five-row list with P ([z_1,z_2,z_3,z_4,b_1]), Q ([24B+1,3,64B+7,64B+15,64B+31]), leaders (1,256B-64), and farther word (P^{z_0}QP^{r'-1}1\,clear(F_c)U_0). Its full 31-carry drain is strict. Next odd E crossing followed by 63 strict carries yields leaders (127,127) and a clear six-row list with

```
P=[24B+1,2,64B+4,64B+8,64B+16,256B-96]
Q=[z0,z1,z2,z3,z4,b1]
```

and farther word (PQ^{r'-1}clear(F_c)U_0); the cancellation (0P^{r'-2}1=Q^{r'-1}) proves the exact alignment. The next odd E crosses the entire clear list, the unit separator, F_c and (P^{x-1}), turning at (QP^y). It returns leaders (1,128) and the near seven marked rows

```
p=[z0,z1,z2,z3,z4,b1,127]
q=[0,24B,1,64B+3,64B+7,64B+15,256B-97].
```

The farther marked list is the crossed F_c plus one near separator of P (r'-1); its Q runs are at least two because x>=4 and F_c's P runs are at least three. Its untouched farther word is (P0P^{y-1}U). This exact result is not a regular secondary frame: it has a farthest Q of zero in its near gadget, plus an internal Q of one. Applying the old Q>=2 hypotheses to this state would be invalid.

## 3. Short-Q gadget lemma

Let the near list have n marked rows, indexed from the far end, leaders (a=1,b=2^n), (p_i\ge2^{i+1}-1), (q_0=0) and (q_i\ge1) for i>0. Suppose every positive residual (p_i-(2^{i+1}-1)) is >=3, including the farthest one. Suppose there is a farther marked target, with all intervening farther rows clear and positive, Q>=2, and the nearest farther row P>=2.

The full (2^n-1) ordinary carries on the near list are valid despite the short Q runs. The farthest row is visited once, as a marked terminal; its Q=0 is never traversed. For every other row, its first visit clears the marker and increments Q before any nonterminal visit, so any traversed Q>=2. Full visits give
(r_i=p_i-2^{i+1}+1,\ s_i=q_i+2^i).
A zero r_i is a clear ghost and merges into the adjacent nearer Q. The surviving farthest row now has Q=1.

This lone Q causes an odd E return across the surviving near rows and the first bit of the next farther P. If that farther P is h+1, the suffix is (PQ^h0\,after). The new inner list has one row for every positive residual, and its full drain is strict: the Q of each next retained row is at least its original scale plus one, hence enough for the inner lower rank's P budget; inner Q is residual minus one, at least two. The next odd D uses the (Q^h0) bridge, then twisted regular segments through the clear farther rows, terminating at the next farther marker. Its effect on the entire far list is exactly **one ordinary carry**. The resulting near gadget has the same short-Q shape.

Here is the closed one-round recurrence. Let (i_0=0<i_1<\cdots<i_{m-1}) be the positive residual indices, set (i_{-1}=-1), and put

```
Qbar_j = sum_{i=i_(j-1)+1}^{i_j} (q_i+2^i)
bbar = 2^(n+1)-1 + sum_{i>i_(m-1)} (q_i+2^i)
p'_j = p_(i_j)-2^(i_j+1)+2^j
q'_j = Qbar_j-2^j
p'_new = 2^(n+1)+2^m-1
q'_new = bbar-2^m
a'=1, b'=2^(m+1).
```

The formulas come from the short drain, ghost merges, odd E, full inner drain and odd D, not a heuristic fit. In particular (q'_0=0), and every other new Q is positive. For scale-divisible rows (p_i+1=2^iw_i), deletion is exactly (w_i=2), and retained (w'_j=2^{i_j-j}(w_{i_j}-2)+1\ge2); the new birth is (1+2^{n+1-m}\ge3). Thus the recurrence on normalized P is a single-drain birth/death system, independent of all farther coordinates.

## 4. A whole far sweep, no individual event evaluation required

In the initial seven-row gadget of section 2 the first six rows satisfy

```
p_i>=2+2^i(4B-1), i=0,...,5,
p_6=127=2^7-1.
```

The bound for z_i follows from the input QBudget; b1>=256B-33 also suffices at index 5. The first six rows retain their positions, decrease by exactly (2^i) per round, and have positive residual >=3 for at least (4B-2) rounds. All other rows are scale-divisible in p+1, initially w=2 for row 6 and subsequently w>=2. Their positive residuals are at least (2^6) and zero residuals delete. The normalized recurrence preserves w>=2 and divisibility. This proves every near-gadget guard for the entire horizon (4B-2), regardless of the deletion events in its birth list.

Let f be the length of the marked far list. Then (f\le |F|+1), so (K=2^f-1\le2B-1<4B-2). The far list has full ordinary-carry P budget: for a retained original rank i, the new P is its old clear Q>=2*2^i+2, which dominates the compressed rank's budget; the near separator P is r'-1>=2B. All far Q>=2. Therefore every one of the K far carries is valid; the nearest far P is >=2 before every one. Each gadget round implements exactly one of these carries. The complete far sweep is consequently safe without knowing **any** of the K near birth/deletion events.

At its endpoint every far row is clear and the exact coordinates are

```
(p_i,q_i,true) -> (p_i-2^(i+1)+1, q_i+2^i, false),
i=0,...,f-1.
```

The near list is the K-th iterate of the explicit one-round recurrence. The opaque word (P0P^{y-1}U) is unchanged. This is a symbolic source continuation through a potentially enormous block, not a materialization of the near iterate. The regular guard obstruction at cycle nine cannot be treated as evidence of F1 reachability.

## 5. Reproduction and limits

Run `node im-results/agent41-f421/ninth_obstruction_cross.js` from the repository root. Tests use the independent exact compressed frontier engine (which was separately validated against literal source transitions) and saturated carry formulas. Results at commits e827505 and cad0107: six constructed scales, 10,088 principal returns checked (99 word/clock checks, 3 very long blocks skipped by the independent-check cap), 12 gadget rounds with source checks, four complete far sweeps with 156 arithmetic gadget rounds, scalar endpoint matched every round, largest symbolic sweep 44-bit. These are synthetic inputs satisfying the conditional frame, not the authentic enormous endpoint. Far sweep safety is the induction in section 4, not inferred from examples.

Next: handle the first return after all represented far marks clear (including the boundary case of a unit separator), then determine whether repeated sweeps can supply a new epoch-level invariant. The authentic ninth-cycle criterion's counts remain unresolved; the complementary safe-ninth case still needs an independent long-horizon argument. A proof of F421 or of BB(6) would require substantially more.


## 6. The complete far sweep can reach the original secondary marker

A stronger source Q bound excludes the potential unit separator. In the exact source projection, let (j=|F|-2) be W's zero-head index. The crossDirect list for the secondary frame has its i-th P equal to the Q of source row i; its following Q+1 equals the P of source row i (nextPRuns_cross). For (j\ge1) the predecessor paired row has P (8\,2^{j-1} w-1), where (w\ge2) by the normalized zero step. Since (B=4\,2^j), the initial Q of W is (Bw-1\ge2B-1). If (j=0) the predecessor is the third fixed row, whose zero-step P is (24M-21-12S=36S+27\ge2B-1) (M=2(S+1), B=4). The first eight flexible cycles subtract precisely their positional threshold from W's P, leave its Q unchanged (no preceding deletions and full Q gain/trim), and preserve its rank. Thus at the ninth frame (q_W\ge2B-1). The separator after crossing has P (r'-1\ge3B-3); after (K\le2B-1) far carries it is at least (B-2\ge2). The other far P runs remain >=3. This uses the actual paired source relation, not the generic QBudget 1 1 alone.

The near safety horizon also covers round K+1, since (K+1\le2B\le4B-2). Perform that round's near short drain, odd E and inner full drain. Write its clear inner list as C, leaders A,D. Let the now-clear farther list have nearest P (h_1+1\ge2). Its opaque remainder is (P0P^{y-1}stail(X,U)). The next source return has **two bridges**, not the previous single bridge: after the regular segments through the farther rows and terminal unit P, the second is (Q^{h_2}0) with (h_2=y-1\ge1), using (0P^{y-1}=Q^{y-1}0).

For lists of actual-length regular segments (s=(q,p)\) with (q\ge2,p\ge1), let
```
I(s)=Q^q P^p
E(s)=Z Q^q P^(p-1)
O(s)=P^q Z Q^(p-1)
costE(s)=8q+4p, costO(s)=4q+8p-4.
```
Extend each by concatenation or summation over lists. The exact two-bridge even D identity is
```
P^A I(ss) Q^h1 0 I(ts) Q^h2 0 I(us) Z V
 -> P^(A+1) E(ss) Z Q^h1 O(ts) P^h2 E(us) Q V
clock = 4A+costE(ss)+8h1+costO(ts)+4h2+costE(us)+10.
```

Proof: the even pairing of the left-scan output begins with pending bit 1. An ordinary segment entered with that pending bit emits the even pairs and keeps 1. The bridge output is (P^h1) (P^h followed by the single bit 1). Entering it with pending 1 gives (1P^h1=11Q^h), producing Z and Q^h and no pending bit. With no pending bit, regular segments emit the odd pairs; a second bridge emits P^h and restores pending 1. The final regular segment list and D turn therefore have the even alignment. The first bridge adds input length 2h+1 and right pair cost 6h+2, i.e. 8h+3; the second adds 2h+1 and 2h, i.e. 4h+1. Together with the ordinary even-return overhead 6 this gives the displayed clock. This is the source decomposition underlying F421DoubleBridge.lean (draft under targeted CI audit).

Take ss to be the segments of the clear inner C with terminal P=1, ts the segments of the farther list ending at its unit P, and us the clear original secondary-tail rows before the first marked target. The original secondary-tail guard supplies (q=z\ge2,p=r\ge2). Thus the displayed identity terminates exactly at that tail marker, not at an undefined source transition. Its second even bounce clears the leading Z, leaving the following explicit **new frontier**:

```
P^(A+2) Q^(D+1) marked(dec(C))
    Z Q^h1
    O(ts)
    P^(y-1) stail(X',U)
```

Here (X'=sTouch(lo)++sTarget(c)::hi) is exactly the original secondary marker decrement (same as sDecrement); the original counter has decreased by one, and its tail budget is preserved. The near list is positive, the first marked zero-P barrier has Q=h1>=1, and the farther odd-output middle has a farthest Q of zero. It is not yet a regular secondary frame. This supplies a full original-tail decrement through the ninth-cycle exception, **without assuming a return to the former regular epoch invariant**.

The implementation afterSweepTail and twoBridge in ninth_obstruction_cross.js (c39e8fde) now reproduce four complete tail crossings at constructed scales. Totals: 18,284 principal returns, 111 exact word/clock checks, 7 long blocks over the independent test cap, 156 arithmetic sweep rounds, and four tail decrements. All checked word and clock equalities passed. At the authentic S the near list remains symbolic; this proves conditional existence of the crossing and the structure of the successor, not an actual evaluated authentic successor or a full nonhalting proof.

The new barrier/crossed-middle shape makes the next question precise: a recursive "barrier sandwich" invariant should allow repeated original-tail decrements. The complementary no-ninth-obstruction branch and the true four event counts are still open.
