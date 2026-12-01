# Bounded arithmetic word summaries for G16

**Status:** exact compressed arithmetic algorithms for the common G16 model. The positive silent-progression certificate in [BoundedSilent.lean](BoundedSilent.lean) passed the shared Lean source closure and fixed-trap target audit in [run 46496308445](https://github.com/FlareZ123/bb6/actions/runs/46496308445), on source revision `8c90c2c76088e76a2659da455c01961e682ac1b8`. The complete bounded-domain silent graph, including both positive and negative leaf/composition cases, and the complete fixed-point cap 3F are certified by [BoundedExact.lean](BoundedExact.lean), accepted in [run 46498019135](https://github.com/FlareZ123/bb6/actions/runs/46498019135) on revision `867d94e84df1faa9271181f20d3e64812dc40056`. The arbitrary-state staircase algorithm remains paper-level with independent executable tests. The new [rank-specific compressed response oracle](RankResponse.md) composes exact five-rank carry counts and provides selected carry-rank / cumulative-mass queries and complete frozen-period power classification, with independent executable tests; no new authentic depth or Lean acceptance is claimed. No authentic all-time trap or power avoidance, raw-table Cover, or global residual decrement is claimed.

The model is Agent27's [CarryStream.lean](../agent27-g16-carry-stream/CarryStream.lean) faithful arithmetic translation of the pinned upstream [G16 reduction](https://github.com/Yeyito777/bbchallenge-discoveries/tree/8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b/bb6-reductions/g16). It applies to a common orbit underlying 16 unresolved tables. It builds on Agent22's exact all-odd affine certificate in `OddRepeat.lean` and Agent27's modulo-five quotient theorem, rather than replacing them.

## 1. Exact bounded silent graph

Fix M >= 2. A finite input word W is made of quiet, addition A(a) and natural carry C(c). On a carry, r=x+c-2 (x>=2); odd r gives y=(r+9)/2 and an addition output, even r gives y=r/2+2 and a carry output.

Define the graph of all initial states and final states for which every intermediate digit (including endpoints) lies in [2,M] and the output has no carry. It is empty or has exactly the representation

    (x,y) = (x0+d*i, y0+i),   0 <= i <= k.

For k>0, d is a power of two; for a singleton k=0 set d=1. Quiet/empty words have the identity graph, A(a) has the identity shifted by a with domain restricted by the cap, and a silent C(c) satisfies 2y=x+c+7 with integral y. Its domain is the appropriate parity class intersected with both endpoint bounds. This proves the leaf rules.

For concatenation of U and V, let the summaries be (x,y,d,k) and (X,Y,D,K). Intersect the interval [y,y+k] with the progression X+D*j (0<=j<=K). If the intersection is empty the composition is empty. Otherwise set

    j0 = max(0,ceil((y-X)/D))
    j1 = min(K,floor((y+k-X)/D))
    i0 = X+D*j0-y.

The exact composed graph is (x+d*i0,Y+j0,d*D,j1-j0); normalize stride to one at a singleton. This is simply relational composition, hence by induction handles any finite DAG of concatenations. All stored coordinates and nontrivial strides are O(log M) bits, independent of the number N of active input carries. In contrast an unbounded affine denominator 2^N needs N+1 bits. Once there are more than log2(M-2) input carries, the bounded silent graph is empty or a singleton (for M=2 this holds from the start).

A diagonal graph pair proves permanent silence for repetition of that exact driver. If the driver contains an active carry, absence of a diagonal in a sufficiently large domain rules out *every* periodic silent fixed point: write F for its total signal mass, with m(C(c))=c+4 and m(A(a))=a. Each transition increases the digit by at most input mass; a carry maps x to at most x/2+m(C(c)). Applying the first carry in the period gives y<=x/2+F. A fixed x thus satisfies x<=2F, and all intermediate states are <=x+F<=3F. Consequently M=3F is a complete cap for this particular fixed-point question. It is not a bound for arbitrary nonfixed starting states. The Lean theorems `fixed_mass_cap` and `exact_no_fixed_trap` in `BoundedExact.lean` certify this bound and its exact exclusion consequence.

## 2. First-carry seek

For every word DAG node additionally store its exact logical length and signal mass. Given a valid input state, if the whole node's silent summary accepts it, the full word is skipped, including exact final state. The total emitted addition mass is x+mass(W)-y by ordinary-level flux conservation.

Otherwise, for a concatenation, inspect the left summary: if it does not accept, descend left; if it accepts, accumulate the left duration and emitted mass and descend right from its final state. At a leaf report the outgoing carry or a bound violation. The induction invariant is that all skipped prefixes are in range and carry-free. Thus the algorithm returns the earliest carry or earliest bound violation, or proves the whole word silent. Given a precomputed summary DAG, it takes at most depth+1 descent visits, each with a constant number of bounded arithmetic operations and exact length/mass additions.

In particular, this is a bounded alternative to constructing Agent22's very large 2-adic affine coefficient merely to find the first outgoing carry.

## 3. Bounded arbitrary-state response monoid

The exact ordinary response (no silence restriction) is also compressible. Write x=5q+r, 0<=r<5. A carry sends r to r'=3(r+c+2) mod 5 and q to ceil((q+K)/2), where K=(r+c+2-2r')/5 (possibly negative). An addition is a quotient translation. Quiet is identity. For each of the five initial residues, store the allowed quotient interval [lo,hi], output residue, output quotient base, first threshold, threshold stride, and threshold count. If the interval is empty store null.

The output quotient starts at base and increases by exactly one at each of the equally spaced thresholds. All thresholds lie strictly above lo and at most hi. A zero-threshold record is constant; a one-threshold record has no meaningful spacing. Normalize those spacings to one. Restrict atom domains by both endpoint bounds [2,M]. The implementation uses signed Euclidean floor/ceiling for the possibly negative K.

For U followed by V, use V's record corresponding to U's output residue. Since each quotient map is nondecreasing and has unit jumps, the preimage of V's valid interval is an interval; its endpoints are found by threshold lower-bound lookup in U. On this interval, each V threshold t which is crossed maps to the first U input where its output is at least t. For internal t this preimage is U.first+(t-U.base-1)*U.step. Therefore the new thresholds are again equally spaced, with stride U.step*V.step whenever at least two thresholds survive. This proves closure and exactness, including the requirement that every intermediate digit stay in range. Clipping is by rejection, not changing machine semantics.

The implementation stores at most five records, each with O(log M)-bit fields, even after 2^100000 logical carries. (An intermediate product of strides has at most twice the bound's bit width.) It evaluates arbitrary initial states, composes words, uses binary repetition, and finds every fixed quotient interval when input/output residues coincide. The fixed search uses the fact that f(q)-q is nonincreasing because quotient increments are zero or one.

This permits direct finite-state periodic response computation on compressed words without materializing huge D=2^N or B, and combines with the silent graph to test the terminal-level trap. It does not construct an arbitrary emitted stream, whose compressed complexity may be much larger, and it does not decide the all-depth problem by itself.

## 4. Reproduction and limits

Run these dependency-free Node scripts:
- `node bounded-silent.cjs`: 4,000 deterministic generated words; 197,544 exhaustive initial-state checks against direct bounded execution, including the fixed-point predicate. 100,000 doublings of C(4) give exactly the singleton (11,11) for a word of 2^100000 carries in [2,100]. See [receipt](synthetic-test.json).
- `node timed-seek.cjs`: 1,000 words and 50,620 initial-state comparisons. A DAG of 4,099 nodes representing C(4)^(2^4096) followed by C(5) finds the first outgoing carry at index 2^4096 from x=11 using two descent visits, with exact prior addition mass 8*2^4096. See [receipt](timed-test.json).
- `node bounded-staircase.cjs`: 6,000 words, 607,280 initial-state checks and 607,280 fixed-point comparisons. After 100,000 doublings of C(4) the complete state map still has only five records; its fixed states are 6,7,8,9,10,11. See [receipt](staircase-test.json).

Initial G16 orbit accelerator experiments independently reproduced the first 24 event tuples; at the one-million-node cap the silent version advanced to 2^55 macro steps versus 2^54 without the optimization. At event 24 it used 815,964 instead of 926,616 nodes. These experiments are preliminary implementation benchmarks, **not an extension of the current repository frontier**: [Agent27's maintained dossier](../agent27-g16-carry-stream/README.md) already reports 53 events through 204640800777807909076459407982096 macro transitions. No new finite orbit result should be promoted.

The next useful integration is bounded-summary evaluation and earliest-carry selection within Agent27's existing periodic driver or Agent8's source proof pipeline, not another independent long scan. A true authentic trap or an all-depth power-avoidance theorem remains necessary.
