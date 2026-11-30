# Depth-free valuation budget for fatal odd suffixes (#746)

**Status:** new all-length paper theorem on the exact reset dynamics, with the five central cross-multiplied inequalities locally kernel-checked in Lean 4.36.0-rc2 in [DepthFreePrecision.lean](DepthFreePrecision.lean). The exact integer [regression](depth_free_precision.py) exercises ordinary, primary-restart and secondary-cancellation branches. The entire signed one-step propagation and arbitrary-length induction are now locally kernel-checked in [DepthFreeStep.lean](DepthFreeStep.lean), and both fatal terminal implications plus a new successful-even-return dichotomy in [DepthFreeTerminal.lean](DepthFreeTerminal.lean). The complete original-machine source adapter [DepthFreeSource.lean](DepthFreeSource.lean) passed [pinned CI 46406969667](https://github.com/FlareZ123/bb6/actions/runs/46406969667) at c40ae772754c1b4a22f48174565370b6177d3fa0 with all eight standard-axiom declarations.

## Theorem

Use the exact literal `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` (current group 484). Start with a genuine even entry at level J≥32, take the first following odd exit, then r further consecutive genuine odd level exits, with arbitrary same-level reset blocks. Let t_i be the outgoing odd valuations of those r additional exits, V their sum, and L the final odd-child level. Write v=2L+5, N=J+2. If this last child is directly fatal or can reach a fatal adjacent even exit after any same-level even block, then

    2^J ≤ 4N^4 (v+1) 3^(V+r) (2v+1)^r.              (DF)

In fact the last power can be replaced by the product of (2v_i'+1), with v_i' the offsets of the individual odd children. This differs from the existing positive precision budget: **none of the same-level depths appear**, including those before the first odd exit, within the r additional exits, and in the final even block. Large exact primary-resonance depths are handled by restarting, not by charging the valuation budget for their length. Secondary cancellation is explicitly charged to its outgoing valuation.

For every fixed c<1/log₂3, a family of such fatal histories with V≤cJ must have

    r ≥ (1-c log₂3-o(1)) J/log₂J.

In particular if all outgoing valuations are uniformly bounded (or V=o(J)), r≥(1-o(1))J/log₂J, independent of same-level depths. This is conditional on the aggregate valuations, not a proof that the authentic root has bounded valuations. The previous unconditional logarithmic-form window remains useful when a secondary cancellation yields a large valuation.

## 1. Exact representation and invariant

Use G(k)=8·2^k−2k−3 and Q(k)=16·2^k+v(k), v(k)=2k+5; level k means G(k)≤x<G(k+1). At a represented odd child write

    x = A C+b, A=2^a, a≤k+3, C positive odd,
    3|C, 3|b, B=|b|+v(k)>0.

Use the first-odd representation from [Agent 7's even-parent theorem](../agent7-746-bitsweep/AllValuationEvenParentFatalExclusion.md). It gives A₀≥2^J/N², |b₀|≤3N², k₀≤2J and a₀≤J+1. Thus B₀≤4N². Whenever B(v+1)<A, the signed terminal obstruction in [SignedDyadicThreeExit.md](SignedDyadicThreeExit.md) excludes both direct fatality and a fatal final even exit, of arbitrary depth.

For a following odd exit, put w=m+1, where m counts same-level resets, P=2^t d with d positive odd, and M=2^(k+4−a). The exact source relations are

    2^w D = A(M−C)+v−b, D positive odd,
    2P+D = A M+v,
    2^(w+t+1)d = A[(2^w−1)M+C]+T,
    T=(2^w−1)v+b.

The new level k' is strictly larger, k'≤k+t+2, v'=2k'+5. Assume B(v+1)<A. We prove either that a new signed representation exists with

    A B' ≤ A' B F, F=3^(t+1)(2v'+1), B'=|b'|+v',       (P)

or that the outgoing valuation itself must consume the remaining precision, A≤B·3^(t+1). The latter is only the secondary cancellation branch.

## 2. Ordinary branch

If b≠v, then 0<|b−v|≤B<A, and the exact deficit equality implies w<a and 2^w≤|b−v|≤B. Indeed if w≥a then A divides v−b; if w<a then 2^w divides it. Consequently |T|≤B(v+1)<A.

If T≠0, write h=w+t+1. The exact divisibility identity gives h<a and 2^h|T. Then

    A'=A/2^h,
    C'=3^(t+1)[(2^w−1)M+C],
    b'=3^(t+1) T/2^h.

All representation conditions persist: C' is positive odd because M is even, and both C', b' are multiples of 3; a'≤k'+3. Taking absolute values and using 2^h=2^w2^(t+1)≤B3^(t+1), we obtain

    2^h B' = 3^(t+1)|T|+2^h v'
             ≤ B3^(t+1)(v+1+v')
             ≤ BF.

Multiplication by A' proves (P). This is the checked ordinary_budget inequality. A long same-level block is paid for by the small signed deficit that made it possible.

If T=0, the bracket [(2^w−1)M+C] is odd, and d is odd, hence h=a exactly. Therefore A=2^w2^(t+1)≤B3^(t+1). This is the checked secondary_budget inequality. No assertion is made that secondary cancellation cannot occur on prepared entries.

## 3. Primary resonance

If b=v, M−C is positive odd, so w=a. The odd source branch requires D=M−C≥v+2. Put q=(D−v)/2>0. As C>0,

    q<M/2=2^(k+3−a), P=2^(k+3)−q.

Thus t=v₂(q), 2^t≤q, and the exact restart is

    A'=2^(k+3−t), C'=3^(t+1),
    b'=−3^(t+1)q/2^t.

It has the required sign/divisibility/exponent properties. Put e=2^t and s=3^(t+1). Since A q≤e A' and e|b'|=s q,

    e A (|b'|+v') ≤ e A'(s+v'),
    A B' ≤ A'(s+v') ≤ A' B s (2v'+1).

This is the checked primary_budget inequality followed by elementary monotonicity. Again there is no charge for w=a: the new precision exponent is rebuilt from the high level rather than divided by the old block length.

## 4. Arbitrary-length induction

Let F_i be the factor in (P) for exit i, and F*=Π_i F_i. Suppose A₀>B₀ F*(v(L)+1). Initially the representation is valid. Inductively compose (P) to obtain

    A₀ B_i ≤ A_i B₀ Π_{j≤i} F_j.

The strict global inequality forces B_i(v(k_i)+1)<A_i (checked compose and guard), so every represented child excludes both fatal forms. At an outgoing secondary cancellation A_i≤B_i3^(t+1), whence cancellation of the positive B_i gives

    A₀ ≤ B₀ (Π_{j≤i}F_j)3^(t+1) ≤ B₀ F*,

contradicting the strict global inequality. Thus all r exits have representations, and the final child's signed terminal guard excludes both fatal routes. Contraposition gives A₀≤B₀ F*(v+1). Substitute the initial bounds and F*≤3^(V+r)(2v+1)^r to prove (DF).

For the asymptotic assertion, use L≤J+log₂(J+2)+2+V+2r. On any family with V≤cJ and r=O(J/log J), L=O(J), hence taking binary logarithms in (DF) gives

    J ≤ V log₂3 + r(log₂J+O(1)) + O(log J).

If r/(J/log J) is unbounded the claimed lower bound is automatic on that subsequence. For bounded valuations, an assumed r=O(J/log J) gives V=o(J). The stated leading coefficient follows in both cases.

## 5. Evidence boundary and application

The five pure inequalities (ordinary_budget, primary_budget, secondary_budget, compose, guard) were checked locally with Lean 4.36.0-rc2, standard axiom profiles only. The proof above uses source equations already established in the signed and positive precision dossiers; the full original-source induction is now accepted in CI 46406969667. The regression enumerates every nonfatal even-entry delta at J=32..128, samples 2,000 further entries at J=129..2000 with fixed seed 746, and exercises 134 prepared primary-to-secondary examples. Output:

    {'limit': 1957, 'ordinary': 300066, 'precision exhausted': 7837,
     'primary': 139, 'safe even return': 63, 'secondary': 134}

Counts are branch events, not independent machine decisions. The regression is finite, and the prepared examples are not asserted blank-reachable. The exact fatal-index cutoff remains 50,000; no new Cover or canonical roster decrement follows. The immediate mathematical leverage is a valuation-sensitive, same-level-depth-free pruning test and a large conditional odd-exit-count barrier. To decide the root one still needs authentic control of long low-valuation odd suffixes or an all-time invariant.

## 6. Successful even returns: a signed depth-free dichotomy

If the last represented child at level L subsequently has a successful adjacent even level exit, let n be the count of same-level resets plus the even exit. The exact narrow band [TernarySuffixSource.lean](TernarySuffixSource.lean) gives

    x + 2^n q = 2^(L+4)+v,     v<q≤2v, v=2L+5.

Whenever B(2v+1)<A, the signed representation forces b=v. Otherwise 0<|b−v|≤B<A and the divisibility of the displayed equation by the smaller of A and 2^n forces 2^n≤B. The residual b−v+2^n q has magnitude ≤B(2v+1)<A and is divisible by A, so vanishes, giving C=M even, contrary to the oddness of C. At b=v one has A | 2^n q and A≤2^n(2v). Since B=2v and A₀ B≤A B₀ F*, cancellation yields A₀≤2^n B₀ F*. Thus for an arbitrary odd suffix either

    A₀≤B₀ F*(2v+1)   or   A₀≤2^n B₀ F*.

For a genuine even entry J≥32 this implies the coarse necessary disjunction

    2^J≤4(J+2)^4 3^(V+r)(2v+1)^(r+1)
    or
    2^J≤4(J+2)^4 3^(V+r)(2v+1)^r 2^n.

This improves the old mixed-depth bound in the cheap-valuation regime. In particular if V=o(J) and r=o(J/log J), the first alternative is impossible for all sufficiently large J and the closing block must have n≥(1-o(1))J. This remains a prepared-entry theorem; it does not show that the authentic orbit has a high even entry or a bounded valuation sum.

[DepthFreeEven.lean](DepthFreeEven.lean) proves the exact signed resonance and closing-depth bound. [DepthFreeStep.lean](DepthFreeStep.lean) now proves the complete three-branch one-step theorem and arbitrary-length propagation for the abstract exact OddExit relation. [DepthFreeTerminal.lean](DepthFreeTerminal.lean) combines those with the existing signed fatal lemmas to prove both fatal-budget theorems and the successful-return dichotomy. All locally compiled under Lean 4.36.0-rc2 with axioms only among propext, Classical.choice, Quot.sound. No sorry, no native_decide. The original-source bridge is now accepted by CI 46406969667; this is not a new Cover or blank-root decision.

The large-loss clustering refinement in [HighLossTriple.md](HighLossTriple.md) improves the leading fatal odd-exit-count constant when the outgoing valuations are uniformly bounded or have bounded mean, without any same-level depth assumption.
