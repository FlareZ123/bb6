# Minimum-slack LC halting cylinders at arbitrary clean depth

**New paper-level exact prepared-configuration theorem, not an authentic blank-root decision.** The sufficient slack in [OuterCollision.md](OuterCollision.md) cannot simply be removed: the LC variants admit infinite families of halts even though every inner counter meets its ordinary full-clean threshold. These give explicit forbidden configurations for any proposed root invariant.

Use the same notation E(x)=20 3^x0 4 3^x1 ... 4 3^xk 2, k>=2, p=5^(k-1), m=x0. Require xi>=9*5^(k-i-1) for 1<=i<k and xk>=1. Let s_i be the excess over those thresholds (s_k=xk-1). Every unspecified inner slack is arbitrary nonnegative. Counts below are successful canonical returns before the terminal F1 query, all with odd output.

| F0 | Conditions | Successful canonical returns | Leading 3 run at final query |
|---|---|---:|---:|
|1LC and 0LC|m=9p-4, s1=0|25p-10|30p-11|
|1LC, k>=3|m=9q+5, 0<=q<p-1, s1=s2=0|20q+5p+11|24q+6p+15|
|0LC|m=9p-13, s1=0|25p-32|30p-36|
|0LC|m=9p-9, s1=0|25p-23|30p-25|
|0LC|m=9p-4, s1=2|25p-7|30p-6|

The first row has one F0 at t=2 then F1 within the same F scan. The second row has one F0 at t=3 and a later F0 at t=2 followed by F1. The last three rows have only one F0 at t=3 before their final F1. [minimum-slack-halts.js](minimum-slack-halts.js) computes the exact primitive cost using the earlier partial clocks and the finite prefix calculations below, including the final successful query prefix.

## 1. Terminal tail

At its last odd phase, strip the leading 3 run of V_i=4 3^xi ... 4 3^xk 2. The remaining word is

    T_i=200 3^s_i 200 3^s_(i+1) ... 200 3^s_k 2.

This follows from the partial clock in PostClean at t=5^(k-i+1)-1, which has countdown phase d=3 and child also at its last odd phase; the residual run is exactly s_i. The one-before-last and two-before-last words replace the first 200 by 201 and 202, respectively, with the same residual s_i and deeper T_(i+1). The latter two are obtained from phases d=2 and d=1 with the same child time. For a terminal suffix 2 set T_(k+1)=2.

For m=9p-4, j=5p-3, n=6j, the b=5 collision of OuterCollision has L=1 and phase 202, X=s1. The local five odd returns end at 3^(n+7)1 3^s1 T_2. This identity remains valid when X=0 (no suffix symbol is needed by these five returns). For s1=0, T_2 starts 200. In both LC variants, the F scan on t=2 consumes this gap and then encounters the following 0 as F1, by the explicit F scan laws of [section-1LC.md](section-1LC.md) and [section-defect.md](section-defect.md). Successful query cost is 4(n+7)+6. The count 5j+5 and leading n+7 give the first row.

## 2. The broad 1LC family

Set m=9q+5 with q<p-1, j=5q+2, n=6j, r=p-1-q. Here the stripped child W is the phase V_2(q) without its leading 3, and its remaining signed deficit is D. With s1=0 the local collision counter is X=D-1. The five common returns give 3^H1 3^X W, H=n+7. Since r>=1, X>=2: the last remaining odd step has leading increment one and deficit increment two, so D>=3. The 1LC gate at t=3 gives 3^(H+1)4 20 3^(X-2)W, cost35+10H.

For r=1, X=2 and W=201 T_3 because s2=0. Five common returns from that gate output give 3^(H+8)1 T_3, at cost319+50H. For r=2, X=4 and W=202 T_3; ten common returns give 3^(H+14)1 T_3, cost968+100H. These are finite opaque-prefix calculations, with T_3 unchanged.

For r>=3, the eight-return direct 1LC normalization in OuterCollision applies, giving 3^(H+10)200 3^(X-4)W at cost660+80H. Regard this as the third countdown of 3^(H+7)20 3^M W, M=X-3=D-4. The last two deficit increments of the child are each two. Consequently exactly r-2 complete five-blocks can be lifted: the final signed actual leading length is one, and all prior deficit guards hold. Subtract the already executed three countdowns from that lift count and cost. The endpoint is 3^(H+7+6(r-2))20 3 202 T_3, because the child now sits two steps before its last odd phase and s2=0. The b=5 local five-return rule gives 3^(H+7+6(r-2)+7)1 T_3. Summing the postgate returns gives 8+5(r-2)-3+5=5r. For r=1,2 the same count and leading formula hold.

Since k>=3, T_3 starts 200; the final F0(t=2) immediately leads to F1, successful cost4L+6. There are exactly 5j+5+1+5r=20q+5p+11 successful returns, and L=n+6r+9=24q+6p+15. No even output intervenes. This proves an entire arithmetic interval of m values for every depth, not merely the last few near the full-budget threshold.

## 3. Three additional 0LC cylinders

In all three cases the first t=3 gate has direct counter Y=2. The exact 0LC base gate produces 3^(H+1)20020 W, at cost49+10H (plus4 if a 212 continuation was replaced by two leading 3). The suffix W starts 201 3^s2 T_3 or 200 3^s2 T_3. The common scan/decoder gives, for either g=0 or g=1 and arbitrary U,

    3 20020 20g U -> 3^2 21 20 10g U -> 3^5 10g U.

The combined cost is128; add 20H when an extra leading 3^H is present. The next F1 query has cost4(H+5)+3. All these traces stop before inspecting U, so s2 and deeper slacks are unrestricted.

* m=9p-13, s1=0: b=5, q=p-2, j=5p-8, r=1, X=2, H=n+7, W=201 3^s2 T_3. Count 5j+5+1+2, leading H+5.
* m=9p-9, s1=0: b=0, q=p-1, j=5p-6. The double-200 transfer advances the one remaining odd child return and gives the gate with Y=2, H=n+6, extra cost4 and W=T_2. Count 5j+3+1+1+2, leading H+5.
* m=9p-4, s1=2: b=5, q=p-1, j=5p-3, r=0, X=2, H=n+7, W=T_2. Count 5j+5+1+2, leading H+5.

This yields all three stated formulas.

## 4. A boundary case with no first even output

For variant 1LA, the prepared E(5,1) reaches 3^20 20 after 16 odd returns at exact successful cost2058, including one F0(t=2). From 3^h20 with *empty suffix*, the common scan consumes 20, exits on absent gap and emits 3^(h+1)20 at cost10h+35. Induction therefore gives a prepared nonhalting growth orbit with no further F0, F1 or even output. Thus the small-slack first-even problem includes genuine infinite odd phases, not only late finite returns. This does not identify an authentic blank ancestor.

## Evidence and implication

147 deterministic comparisons of the exact accelerated family formula against the previous independent canonical driver passed, covering depths2..6, both endpoint q values and interior q values, varied deeper slacks, terminal configurations, successful return counts and costs, and gate counts. Reproduce with `node test-minimum-slack-halts.js`. An exploratory finite scan of small-slack cases also found other non-3 gate queries; those are not asserted as a complete classification.

The result gives an unbounded-depth obstruction even inside the ordinary inner-funded regime; in particular a proof that just excludes the previously known two/three-clean-counter cylinders is insufficient for the LC variants. It makes no claim that any authentic blank orbit reaches a cylinder or avoids all of them. No local Lean compilation, new source Cover, or global decrement has been achieved.
