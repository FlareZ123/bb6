# F421: birth-order deletion deadlines and exact dyadic ancestry credit

**Status:** new exact mathematical reduction of the source-projected paired tertiary recurrence, with deterministic independent replay checks. This is not a new Lean-accepted theorem or F421 decision. It computes a finite birth prefix at an arbitrarily distant horizon without iterating the intervening time or evolving all paired coordinates at every step. The entire authentic 2^8214-1-birth endpoint is still unresolved.

## 1. Independent finite deletion deadlines

Use the normalized rows (w,v,c) of [TertiaryNormalized.md](TertiaryNormalized.md), indexed by their stable birth IDs. Every earlier row's dynamics depends only on rows before it, not later births. Let a,b1,b2 count the A, B-one and B-two deletions among earlier rows during a given positive transition. Set F=2^(a+b1+b2), g=2^(b1+b2), j=2^b2. The current row is deleted exactly when w<=T, where

    T=4 if a=0,b1=0;
    T=3 if a=0,b1>0 or a=1,b1=0;
    T=2 otherwise.

At w=2 it is an A deletion; w=3 with a=0 gives B-one; w=4 with a=0,b1=0 or w=3 with a=1,b1=0 gives B-two. This follows immediately from W_A=2^a(w-2) and the existing normalized B deletion test. A surviving row has

    w' = F*w-(2F+g+j-1).

The new birth at that step has w=1+2F+g+j and v=4F+g+j-2, with no terminal merge credit because the previous last birth always survives. The initial (5,4) is the same formula with zero deletions.

**Finite-lifetime theorem.** Every individual birth is deleted at a finite subsequent positive time, regardless of future births. Induct on the birth ID: each earlier row has a finite death time; beyond their maximum death time the new row sees no prefix events and decreases by exactly 3 until w=2,3,4, when it is deleted. This theorem concerns the indefinitely continued positive tertiary recurrence, not a physical epoch that ends at a finite prescribed time. It does not bound the number of simultaneous live rows uniformly.

## 2. Compose survival maps and seek the first failure

A time interval of already-known earlier-row events has a partial affine map

    w -> 2^d*w-B, defined precisely on integers w>=L.

For one time step take d=a+b1+b2, B=2*2^d+g+j-1, L=T+1. A gap of k event-free steps has d=0, B=3k, L=3k+2. For intervals X followed by Y, their composite is

    d=d_X+d_Y,
    B=2^d_Y B_X+B_Y,
    L=max(L_X,ceil((L_Y+B_X)/2^d_X)).

The formula is exact because each map is strictly increasing on its survival domain. Its threshold covers every intermediate deletion test, not just the final w. Thus store all death events of earlier birth IDs in a balanced time-keyed tree; each subtree's aggregate includes the gaps between its event keys. Query the birth time to obtain its birth parameters, traverse future subtrees, skip any block whose threshold is met, and descend into the first failing block. If no earlier event remains, the next death occurs after floor((w-2)/3)+1 event-free steps. Insert that newly determined death and its type. This is well-founded birth-order induction: inserting later births cannot change the event times or types already recorded for earlier ones.

A balanced tree uses logarithmically many aggregate blocks for a range or first failure (expected logarithmic height for the deterministic-seeded treap implementation); each block takes a fixed number of arbitrary-precision operations. Integer magnitudes may grow very large, so this is not a bit-complexity or astronomical-total-birth claim.

## 3. Exact paired coordinates from the same deadline index

Let z=w+v. At one positive step, consider consecutive deleted rows followed by a survivor, whose new positional index is r. The normalized formulas give

    z'_survivor = sum_{i in the merge group} 2^(i-r) z_i - 1,

where i is the old positional index. Indeed an A deletion transfers f(v+2)=f z (w=2) into its A credit; B deletes transfer g(W_A+V_A); the two survivor coordinates add to g(W_A+V_A)+R_B-1. Thus the **physical weighted credit 2^i z_i is conserved under deletion/merge, with exactly 2^r subtracted per surviving old row.** The new birth has z=6F+2(g+j)-1.

For a birth ID i, let D_i(t) be the number of deaths by time t of earlier birth IDs. Its rank while alive is r_i(t)=i-D_i(t). Its individual birth credit is 2^r_i(i) z_i(i). Its individual survival charge through horizon T is

    sum_{t=i+1}^{min(T,death_i-1)} 2^r_i(t).

A deleted row pays no charge on its deletion step: its entire residual credit is carried to the next surviving row. Contributions may be signed individually, but their group sum is the actual nonnegative physical credit. The ancestry intervals remain ordered contiguous birth-ID intervals; at time T a surviving row's exact physical credit is the sum of birth credits minus survival charges over its ancestry interval. Dividing by 2^rank and subtracting the separately computed w gives v. Ancestry c is the interval length. For a truncated prefix, trailing dead contributions belong to the untracked suffix and are retained as a pending signed credit rather than assigned to an earlier survivor.

The survival charge admits the same tree aggregate. For a time block with d prefix deaths and cumulative deaths D(t) since its start, put C=sum_t 2^(d-D(t)). Then concatenation X,Y gives

    C=2^d_Y C_X+C_Y.

A gap of k steps has C=k; a single event step has C=1, because all its deaths precede the survivor's output rank. Starting at rank r, the block's charge is exactly 2^(r-d) C. This is why the index reconstructs all paired coordinates at a specified horizon in birth order, without repeatedly updating v and c or simulating the long time gaps.

## 4. Evidence and limits

Run `node tertiary_death_index.js`. The built-in suite compared 9 finite-prefix/horizon pairs against independent full paired recurrence and event-free skipping, 361 endpoint rows, 3059 deaths before the selected horizons, and **all 3420 deletion times and types** after continuing each finite prefix through its last death. The largest tested complete-schedule death time had 246 bits. An additional indexed 8,192-birth endpoint used 231019 tree-node visits and produced 988 live rows, with all scheduled death times finite and maximum 979 bits. These are exact arithmetic tests, not source-kernel verification.

This supplies a new event-index and weighted-credit interface for symbolic prefix composition. It does not solve the key problem of generating a compressed schedule for the authentic astronomical number of births, and is not an excuse to rerun the previous 197-row protected-prefix computation. Next investigate repeated schedule blocks and whether the recent-tail gate can be bounded from their event-count summaries.
