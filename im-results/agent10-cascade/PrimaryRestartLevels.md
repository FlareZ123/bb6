# Sparse primary-restart levels and a depth-free even-return obstruction (#746)

**Status:** exact elementary paper theorem from the source-accepted [signed depth-free dynamics](DepthFreePrecision.md), [first-even-parent decomposition](../agent7-746-bitsweep/AllValuationEvenParentFatalExclusion.md), and [positive-residue growth](LongOddEvenReturn.md). The accompanying [exact BigInt regression](primary_restart_levels.mjs) compares the classification with the actual deficit/odd-parameter recurrence for 74,130 prepared even-entry parameters at levels 32–384 and 33 constructed candidate parameters (overlapping examples are counted twice). No new Lean certification or authentic-root decision is claimed.

## Main theorem

Let a genuine even entry at level J>=32 be followed by its first odd level exit, then r>=2 additional odd exits, then a closing even exit of arbitrary same-level depth. Let L be the last odd level, U=2L+5, V the sum of the r additional valuations, and F=prod_i 3^(t_i+1)(2v_(i+1)+1) their exact depth-free weight. Define

    C_s=3^(s+2), Delta_s=floor(log2(C_s))-s-2,
    M_s=2^(Delta_s+s+3).

The exceptional initial-level set E is the union of these four integer sequences (discard values J<32):

    2J = 3^(s+1)-2Delta_s-5,                  s>=1;
    2J = u*3^(s+2)-2Delta_s-13,               s>=0, u in {1,3,5}.

For every J outside E the closing even exit requires

    2^J <= 4(J+2)^4 F (2U+1)
         <= 4(J+2)^4 3^(V+r)(2U+1)^(r+1).                 (R)

In contrast with the existing signed successful-return dichotomy, the closing depth does not occur in either term of this obstruction. The exceptional set is exceptionally sparse: each of the four sequences has at most one element in any [X,2X] with X>=32, and E has O(log X) elements up to X. The statement concerns prepared histories, not just the observed root.

The reason is structural: **every first odd primary restart in a signed-precision-guarded chain must occur at its first or second represented odd child**, and those two possibilities have explicit sparse parameter families. Here a primary restart means b=v followed by an odd exit, not a closing even exit. A large same-level run is not by itself a primary restart.

## 1. The first possible primary restart

Use the exact first odd entry following a genuine even entry, as in [AlternatingEvenReturnRigidity.md](AlternatingEvenReturnRigidity.md):

    delta in [J+3,2J+4], m=ord2(delta), e=delta/2^m,
    c=J+(5-e)/2, s=ord2(c), u=c/2^s positive odd,
    a=J+1-m-s, C=3^(s+1)(2^(m+2)-1),
    b=3^(s+1)u, x=2^a C+b.

Write k for its exact level, v=2k+5, M=2^(k+4-a). The first-odd bounds give 2^a>16(J+2)^3, b>0, k<=2J; in particular 2^a>b+2v. At b=v the same elementary resonance classification already proved in AlternatingEvenReturnRigidity section 2 applies, since that classification used only b=v, not whether the following exit is even. Hence m=1,s=0 or m=0,s>=1.

At resonance the deficit is 2^a D, D=M-C positive odd. The exact source rule makes the subsequent exit odd iff D>v. Also M/2<C<M: the upper bound follows from positive deficit; the lower source band gives 2^a(C-M/2)>=-2v+2, and the large 2^a and odd C force the strict inequality (M/2 is even). Thus D<C.

If m=1,s=0, C=21<v, so no odd restart. If m=0,s>=1, C=C_s, b=v=3^(s+1)u; D<C=3*3^(s+1) forces u=1, because u is positive odd and D>v. The exact level is k=J+Delta_s: the small positive residue cannot move the odd coefficient across either scaled power-of-two level seam. Explicitly the source band and b+v<2^a imply 2^(k+3-a)<C<2^(k+4-a); taking binary logarithms yields the formula. Thus M=M_s and

    v=3^(s+1), 2J=3^(s+1)-2Delta_s-5, delta=2J+5-2^(s+1).

The further exact test is D>v, equivalently M_s>4v. The next odd valuation is precisely one, since its low parameter q=(D-v)/2=M_s/2-2v has ord2(q)=1. Conversely if J>=32, delta is in the genuine even-entry range and these equalities/test hold, the displayed exact decomposition and deficit prove the odd restart. This is not a probabilistic filter.

## 2. The second possible primary restart

Suppose the first represented odd child does not resonate and takes one more odd exit while the signed guard holds. Its new ordinary residue is

    b1=(3/2)^(t+1) (2^(-w)b+(1-2^(-w))v),

where w>=1 is its full deficit valuation. If b1=v1 at the next child, the positive-residue equality argument of [LongOddEvenReturn.md](LongOddEvenReturn.md), section 2 applies before making any assertion about the subsequent exit: necessarily w=1,t=0,m=0, k1=k+1, and

    b=(v+8)/3, v1=v+2, v1+6=3^(s+2)u=C_s u.

For clarity, w>=2 gives b1>(v1) by the lower bound (9/8)(3/2)^t v and v1<=v+2t+4; t>=1 gives the same strict inequality starting at t=1 since v>=71. Therefore w=1,t=0 and the exact t=0 band gives k1=k+1. Solving b1=v+2 gives the formula for b. If m>=1, b>=3*(3/2)^s*(J+3)/2>(2J+2s+17)/3>=b, a contradiction (check s=0 and induct). Thus m=0.

The new high exponent is a-2, the new coefficient 3(M_s+C_s), and the new high seam coefficient is 8M_s. Consequently

    D1=5M_s-3C_s, v1=u C_s-6.

The first source band gives C_s<M_s<2C_s, so M_s<=2C_s-2 and D1<=7C_s-10. An odd primary restart now requires D1>v1, hence u<7; since u is positive odd it is 1,3 or 5. We obtain the remaining three exceptional sequences

    2J=u*C_s-2Delta_s-13, delta=2J+5-2^(s+1)u,

with exact additional test 5M_s-3C_s>u*C_s-6. Conversely these tests and the genuine delta interval produce the stated second primary odd restart: the first residue is nonresonant; v-b=2(u*C_s/3-4) has valuation one, and v+b=4(v+2)/3 has valuation two. Under the initial large precision guard this gives w=1,t=0, the positive residue b1=v1, and the exact deficit above.

The restart valuation is also explicit. Its low parameter is

    q1=(D1-v1)/2=5M_s/2-((3+u)/2)C_s+3.

For u=1 or 5 it is odd. For u=3 it equals 5M_s/2-3(C_s-1); its valuation is ord2(C_s-1), since M_s/2>C_s/2>4(s+2)>=2^ord2(C_s-1) for s+2>=3. The last bound is elementary: for n odd, ord2(3^n-1)=1, and for n even it is 2+ord2(n), by factoring successive differences of squares. The case s=0 has no J>=32 in these families. Hence the second restart valuation is at most 2+floor(log2(s+2)), i.e. O(log log J).

## 3. No later first restart while signed precision is guarded

Start with the exact positive b0 and let A_i=2^a_i, B_i=|b_i|+v_i. Suppose

    A0>B0 F(2U+1).

Every prefix is guarded by B_i(2U+1)<A_i, by the source-accepted depth-free ratio induction. In the ordinary branch the residue is the positive convex combination from section 2 times (3/2)^(t+1), so a secondary cancellation cannot occur while b>0. The elementary inequalities of LongOddEvenReturn give, for every such ordinary step at k>=32,

    b>0 implies b_next>=2v_next/3;
    b>=2v/3 implies b_next>v_next.

For reference, 9*3^t*v>=8*2^t*(v+2t+4) for v>=32 by induction on t. The positive convex combination is at least v/2, or at least 5v/6 when b>=2v/3. Multiplication by (3/2)^(t+1) gives both inequalities using the level cap. Thus after two ordinary steps b>v, and that strict inequality is preserved by each subsequent guarded ordinary step. No first primary restart can occur at a third or later represented child.

For J outside E, sections 1–2 rule out each early odd primary restart, so all r steps are ordinary and b_r>v_r. A successful closing even exit with deficit equation

    x_r+2^n q=2^(L+4)+U, U<q<=2U

under B_r(2U+1)<A_r forces b_r=U by the signed even-return lemma. This contradicts b_r>U. Therefore A0<=B0 F(2U+1); apply the accepted initial bounds 2^J<=(J+2)^2 A0 and B0<=4(J+2)^2 to obtain (R). This uses no closing-depth term and no upper bound on same-level depths.

More generally the same conclusion holds at an exceptional J if its actual first two represented odd exits are not one of the exact parameter families above. It is possible to implement that test on the prepared even-entry parameter delta without constructing the large tape integer.

## 4. Counting the exceptions and scope

As s increases by one, Delta_s increases by zero or one (since 1<log2 3<2). For each of the four candidate sequences J_s, direct subtraction gives J_(s+1)>2J_s whenever J_s>=32. Therefore each has at most one candidate in [X,2X] for X>=32 and at most O(log X) candidates up to X. The exact deficit tests discard additional candidates. The candidate sets are not disjoint; this is an upper bound on their union.

The regression computes exact positive deficits, odd parameters, child levels and residues independently of the proposed sparse tests; it verifies both early-restart families and their outgoing valuations. It includes genuine prepared counterexamples to a universal exclusion (e.g. first restart J=116,delta=205; second restart J=32,delta=61 and J=113,delta=207). The 74,130 exhaustive parameters and 33 constructed tests yield 6 first and 22 second restart events counting overlap. The paper theorem does not depend on these counts.

For the authentic root, the last even exit observed in the large exact simulation is at a small level; an all-time odd-suffix theorem is still absent. The new result restricts hypothetical high even-return paths and supplies an exact sparse-restart routing criterion for signed-budget inverse investigations. It does not improve the certified 250,000 fatal-index cutoff or yield a Cover. Local shell/Python tool calls failed with ClientError before execution; the BigInt regression ran in the JavaScript tool. A focused Lean adapter for the two early classifications and positivity induction remains to be compiled, reusing the existing dispatcher rather than creating a workflow.
