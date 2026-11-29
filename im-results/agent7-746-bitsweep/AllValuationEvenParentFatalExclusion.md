# #746: even-parent entries cannot produce a last odd reset before a halt, for any valuation

**Status:** new all-index paper proof using the existing exact source-reset arithmetic. For every source level K≥32, an entry produced by an even exit from K−1 cannot be the level of the last odd reset before a fatal height, whether the odd child is itself fatal or reaches fatality via same-level even resets and one final even exit. The outgoing odd valuation t is unrestricted. This closes the even-parent alternative of Agent 10's [all-t history join](../agent10-cascade/ALL-T-ROOT-ODD-EXIT-HISTORY-JOIN.md) in both fatal-tail cases, not the odd-parent alternative. Original-source Lean composition is not yet checked. The authentic blank-root decision remains open.

The literal table `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` is group 484 in the 29 November expanded holdout list and is not one of the nine pending community decisions.

## 1. Exact decomposition forced by even entry

Use the authenticated level/deficit arithmetic in [SweepAlternatingExits.lean](SweepAlternatingExits.lean), [SweepShortEvenEntry.lean](SweepShortEvenEntry.lean), and the exact fatal-tail equations in [ADJACENT-EVEN-FATAL-ODDPART.md](../agent10-cascade/ADJACENT-EVEN-FATAL-ODDPART.md). Write p=2^K. An even-parent entry has deficit

    D0 = 4p + δ,       K+3 ≤ δ ≤ 2K+4.

After m same-level even resets, the outgoing odd reset has odd deficit D, so D0=2^m D. Its source parameter P satisfies

    P = 8p+K+(5−D)/2 = 2^t d,   d positive odd,
    6p+1 ≤ P ≤ 8p−1.

Since δ<4p, m<K+2 (otherwise 4p divides both D0 and δ). Consequently 2^m divides δ. Put e=δ/2^m; then e is odd because D=2^(K+2−m)+e is odd. In particular 1≤e≤2K+3. Define

    c = K+(5−e)/2,    1 ≤ c ≤ K+2.

The exact parameter becomes

    P = (2^(m+2)−1)·2^(K+1−m) + c.             (1)

For K≥32, the large power 2^(K+1−m) ≥ 2^K/(K+2) > K+2 ≥ c, using 2^m≤δ≤2(K+2). Thus the valuation of P is exactly the valuation of c: t=v₂(c), and 2^t≤K+2. This is a new logarithmic bound on the **outgoing odd valuation**, distinct from the previously checked logarithmic bound on the number m of same-level even resets.

Set a=K+1−m−t>0, Q=2^a, and b=3^(t+1)c/2^t. The odd-reset child coordinate x=2u+5=3^(t+1)d has the form

    x = 3^(t+1)(2^(m+2)−1) Q + b,              (2)
    0 < b ≤ 3(K+2)^2,    3 | b,
    Q ≥ 2^K/(K+2)^2.

Here b is an integer since 2^t divides c. The b bound follows from (3/2)^t≤2^t≤K+2.

## 2. Uniform separation of the small and large parts

For all K≥32,

    2^K > 16(K+2)^5.

At K=32 this is 4,294,967,296 > 726,966,784. Induction follows from (35/34)^5<2 and the decreasing ratio (K+3)/(K+2). Hence

    Q > 16(K+2)^3.                             (3)

By the source band, 18p < x < 24p(3/2)^t ≤ 24p(K+2). Let G(i)=8·2^i−2i−3. If i is the fatal index for a direct hit or the first-failure level of the odd child, G(i)≤x<G(i+1) in the latter case and G(i)=x in the former. In both cases i≥K+1 since x>G(K+1). As G(i)≥4·2^i for i≥2, we obtain 2^i≤6p(K+2)≤2^(2K), so i≤2K. In particular Q divides both 8·2^i and 16·2^i.

## 3. Direct odd-output fatality is impossible

If x=G(n), reduction modulo Q in (2) yields

    Q | b+2n+3.

But 0<b+2n+3≤3(K+2)^2+4K+3≤4(K+2)^2<Q by (3). Contradiction. No assumption on t beyond its forced bound was used.

## 4. A final even exit after the odd reset is impossible

Suppose the odd child first enters level L≥K+1, performs r≥0 same-level even resets, and its next even exit is fatal. The exact fatal equation is

    x + 2^(r+1)(4L+10) = 16·2^L+2L+5.

Put v=2L+5 (positive odd), w=r+2. Then

    Q | b+(2^w−1)v.                             (4)

Here v≤4K+5≤(K+2)^2. If b=v, then 3 divides v because 3 divides b. The original fatal equation becomes x+2^w v=16·2^L+v. Its left side is divisible by 3 while its right side is not, a contradiction.

Otherwise b≠v. The magnitude |b−v| is at most 4(K+2)^2<Q. If w≥a, (4) implies Q divides b−v, impossible. If w<a, (4) implies 2^w divides the nonzero integer b−v, so 2^w≤|b−v|≤b+v. Therefore

    0 < b+(2^w−1)v
      ≤ (b+v)(v+1)
      ≤ 4(K+2)^2 · 4(K+2)
      = 16(K+2)^3
      < Q,

contradicting (4). This exhausts every r and every t.

## 5. Consequence for the authentic fatal history

The existing source-certified alternating-exit theorem eliminates two consecutive high-level even exits. Thus after the last odd reset, the fatal tail is either a direct odd-child hit or one final even exit, possibly preceded by same-level even resets. Sections 3 and 4 eliminate both cases if the last odd-reset level K≥32 was entered via an even exit. It follows that any such high-level fatal history must enter its last odd-reset level from an earlier **odd** reset. The odd-parent history join remains live for all outgoing valuations, including t≥2. This theorem does not itself rule out a halt from K<32; the existing original-source 50,000-level cutoff can be used separately after establishing the exact low-level tail bound.

This is an all-index arithmetic exclusion, not a finite residue scan or an assertion that #746 never halts. It extends the previously derived t=0 and t=1 even-parent exclusions to the full t≥2 domain. Next: use this reduction to concentrate on odd→odd history joins and formally compose the source interfaces.