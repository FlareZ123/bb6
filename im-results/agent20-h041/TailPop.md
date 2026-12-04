# H041: arbitrary-duration separated tail pop and autonomous two-gap elimination

**Status:** exact mathematical identities in the word-return model. No original-source Lean acceptance, no whole-machine nonhalting proof, and no global Cover decrement. The new [tail_core.py](tail_core.py) certificate replaces the dimension-by-dimension tail-pop experiment with a uniform theorem and an exact two-gap terminal obstruction.

Write A=02, B=22, P=002, C=00. The suffix normalizer F rewrites the scanned pairs through the first second digit 0 into K(d)=0^(1+d/2)2, preserving the unscanned suffix. For a finite raw suffix W let N(W)=A^p U be its complete normalization in c F calls, where U has no leading A. Define the **loss** l=c+1−p. All raw suffixes appearing below have odd c and p=(c+1)/2, with D=(c−1)/2=l−1. For a P lift with gap g≥l, [Deficit.md](Deficit.md) gives
```
N(P A^g W)=A^(2c+2) B A^(g−l) U,
c'=4c+3, p'=2c+2, l'=4l.
```
The loss therefore measures the exact decrement induced on a preceding separated gap; it is not itself a primitive-step count.

## Arbitrary last-gap countdown and reset, uniformly in dimension

For r≥8 let the actual root normal word be V_r(a)=B A^a0 ... B A^a(r−1) 3. Put b=a(r−1), H=4^(r−1), h=H/4, and suppose
```
a0 >= 10^6 H,
ai >= (b+32)*4^(r−1−i)+100  (1<=i<r−1).
```
Here b can be **any nonnegative integer**, without an explicit upper bound. After b+3 terminal events, the word is again odd-three; the intervening event types are b+1 odd-three, stop-three, odd-two. The last gap has been removed. Every old interior gap survives as an exact trailing block:
```
ai' = ai−(4b+6)*4^(r−2−i)   (1<=i<r−1).
```
Let n=floor(b/15), t=b mod 15, C_r=24535H+3451156, R_r=73590H+10353468. Define
```
X = (a0+C_r/2)*3^n−C_r/2.
```
The new leading block is the following affine function of X,h; entries in the table are triples (x,y,z) denoting xX+yh+z. The final column gives the exact root-return count in the residual t+3 events, in the same notation. The n full cycles contribute separately 6 times the geometric sum of the leading gaps plus nR_r, as in [Cycle15.md](Cycle15.md).

| t | Leading block | Residual root-return triple |
|---:|---|---|
|0|(0,48,−8); (1,−6,2)|(0,120,−14)|
|1|(0,96,−23); (0,24,3); (1,−10,2)|(0,320,−46)|
|2|(0,192,−8); (0,40,−6); (1,−14,2)|(0,640,−28)|
|3|(0,384,−23); (0,96,3); (0,24,−6); (1,−18,2)|(0,1440,−60)|
|4|(0,768,−8); (0,160,−6); (0,8,−6); (1,−22,2)|(0,2720,−42)|
|5|(0,1152,−295); (0,480,71); (0,120,11); (1,−26,3)|(0,5152,−618)|
|6|(0,768,−3); (0,0,794); (0,928,−473); (0,104,11); (1,−30,3)|(0,5280,1012)|
|7|(0,1536,9529); (0,384,−2385); (0,864,−472); (0,88,11); (1,−34,3)|(0,8480,20074)|
|8|(0,3072,−3); (0,0,9530); (0,640,−2385); (0,800,−472); (0,72,11); (1,−38,3)|(0,13600,20072)|
|9|(0,6144,114361); (0,1536,−28593); (0,384,−2384); (0,736,−472); (0,56,11); (1,−42,3)|(0,26400,248798)|
|10|(0,12288,−3); (0,0,114362); (0,2560,−28593); (0,128,−2384); (0,672,−472); (0,40,11); (1,−46,3)|(0,46880,248796)|
|11|(0,18432,1257929); (0,7680,−314485); (0,1920,−21441); (0,608,−471); (0,24,11); (1,−50,3)|(0,85792,2764658)|
|12|(0,12288,−3); (0,0,1715594); (0,14848,−543317); (0,1664,−21441); (0,544,−471); (0,8,11); (1,−54,3)|(0,87840,3451152)|
|13|(3,89946,3451156)|(6,269780,10353468)|
|14|(0,12,−3); (3,98136,3451157)|(6,294382,10353466)|

**Proof.** The 15-cycle theorem uses the complete separated-tail count and at most one exposed layer. Its hypothesis on the last gap can be weakened from 132 to 15 for a single cycle: at the beginning of each of the 15 events the last gap is at least 1, so the bottom P lift over C3 is separated (loss 1). The other gaps retain the original sufficient bounds at each cycle start because the stronger hypothesis leaves at least 32 times their positional weight plus 100 after the countdown. The opaque layer arguments and complete suffix clocks of Cycle15.md are unchanged. Apply n cycles, obtaining X and residual last gap t with all interior gaps decreased by 15n times their original positional weights.

For the remaining t+3 events use the finite terminal-core path
```
B A^t 3 -> ... -> B 3 -> 23 -> 2 -> 3.
```
For a positive last gap the local raw normalization has c=7,p=4,l=4; the last three transitions have (c,p,l)=(5,3,3),(3,2,2),(1,1,1). Total loss is 4t+6. Prepending r−2 separated P layers multiplies loss by 4 per layer. At each event the effective opaque normalization scale is h*l. In tail_core.py take h=4^6(1+3z0), X=4*10^6*h+z1, and first middle gap >=(4t+40)h/4+100, with arbitrary independent nonnegative excess. The inherited stronger bound implies this. All deeper gaps need the correspondingly scaled bound, which ensures separation throughout. Only the first layer can be exposed; every other gap is protected by the separated lift. Odd3 and stop3 use the same root conversion (three special zero-stop returns before the stable B prefix). Odd2 instead has J(2)=B, so the first gap is stable immediately and the suffix normalizes directly. The checker verifies output and guards over the entire symbolic domain and reports the table. The symbolic residual proof does not claim a primitive clock formula; the root-return count is exact.

The total decrement of an old interior gap is
15n*4^(r−1−i)+(4t+6)*4^(r−2−i)=(4b+6)*4^(r−2−i).
This is a full unbounded countdown and reset, not a sampled event range. The earlier finite-dimension t=0..16 certificate remains in tailpop.py. The new theorem does not assert that the generated leading block satisfies the same hypotheses again.

## Exact autonomous two-gap elimination criterion

This is a separate **suffix model**: an event acts on a stripped normal suffix, applies K to all its scanned pairs (including the terminal pair if even stop3), appends the terminal raw core, normalizes with F, and strips leading A. It deliberately omits the special root J operation. Its applicability to a full root requires a proved separation or collision shield; arbitrary prefixes can otherwise change terminal alignment.

Start from U(a,b)=B A^a B A^b 3 with a,b>=0. Repeated autonomous suffix events reach the safe core 3 in finite time **except exactly when a=4b+4**. On that hyperplane the process instead reaches the even all-pass core B. This is a dangerous core, not an immediate primitive halt.

Let q=min(floor(a/4),b), A0=a−4q, B0=b−q. The first q events have c=31,p=16,l=16 each and subtract (4,1). If B0>0 then A0<=3. At the collision:
```
A0=0: U -> B A^B0 3      c=9
A0=1: U -> B 03          c=13+6B0
A0=2: U -> B A^B0 3      c=21
A0=3: U -> B 23          c=23+6B0
```
These identities also hold at B0=0. The checker verifies all 16 cases (b=0,1,2 and b>=3 with symbolic excess) from the exact F/G rewrite equations, including six-call traversal, and checks p=(c+1)/2. For B0=0,A0>=3, separated lift over P C3 gives U -> B A^(A0−3) 23 with c=23,l=12. The next stop3 event is B23 -> B0 (loss 3) for A0=3; BA23 -> B (loss 7) for A0=4; or B A^(A0−3)23 -> B A^(A0−5)2 (loss 8) for A0>=5, by separated lift over P0. Here B0 as a **word** means B followed by digit 0; B0 as a parameter in equations above is the residual last gap.

The one-gap suffix B A^g3 (also B A^g2 with odd terminal 2) eliminates to 3 in g+3 events with total loss 4g+6. The small residual words complete along
```
B03 -> B0 -> 23 -> 2 -> 3         losses 2,2,2,1
B23 -> B0 -> 23 -> 2 -> 3         losses 3,2,2,1.
```
All finite identities are checked literally. Combining the countdown, collision and terminal paths gives this exact **total event count E and total loss L**:

| Condition after q events | E | L | Outcome |
|---|---:|---:|---|
|A0=0|b+4|4b+12q+11|3|
|A0=1|q+5|3b+13q+14|3|
|A0=2|b+4|4b+12q+17|3|
|A0=3|q+5|3b+13q+20|3|
|A0=4, B0=0|b+2|16b+19|B (danger)|
|A0>=5, B0=0|a−3b|4a+6|3|

All cases are disjoint and exhaustive. There is no need to evaluate q literal events or to build a gap of length B0.

## Guard hierarchy and relevance to the authentic orbit

For the autonomous safe two-gap path above, any chain of preceding normal B/A layers remains separated throughout if its initial gaps (counting from the right, with nearest preceding gap g0) satisfy
```
gj >= 4^j L.
```
Indeed the loss of each event is positive; each gap pays the corresponding weighted loss, so the remaining cumulative budget always dominates the next required separation. The chain retains its B defects, subtracts exactly 4^j L from its gaps, and ends with core 3. This follows by induction on the events and layers, not a heuristic growth estimate.

For the authentic event-14038 frontier, the final two gaps are a=199,b=19415. The autonomous criterion gives q=49,A0=3,B0=19366, E=54,L=58902. The nearest preceding gap 198159 can pay this entire loss, leaving 139257. The next preceding gap 1901713332 also exceeds 4L. This exactly explains the previously observed terminal reset after event 14092 and its 139257 last gap. **This agreement is a structural explanation, not a new unconditional proof of the complete authentic trajectory**: the root head can interact with the separated chain, and the head-compatibility theorem above covers a one-gap countdown, not every two-gap head phase.

The remaining problem is to guarantee compatibility of the head with arbitrary successive tail eliminations and to exclude a=4b+4 at all future exposed two-gap cores. In particular the loss hierarchy is only a sufficient finite-phase guard; it is not an inductive all-time invariant, and the explicit dangerous hyperplane prevents an unconditional claim that all prepared odd-three words are safe.

Reproduce: run python tail_core.py beside all_dimension_cycle.py. This ran locally for all 15 residual values over the uniform r>=8 symbolic domain, and all two-gap collision/terminal identities passed. Source SHA256 31ec61c6360a8d28f4d42d0567677b1bc30ab8fd584572d2bf31732d4288d29c, Git blob 6a5ca390591de6486678471995958f3a0b235120. No Lean theorem or original-machine Cover is claimed.
