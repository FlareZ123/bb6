# Global packing of consecutive precision losses for #746

## Statement and scope

This is a paper-level consequence of the exact signed odd-exit recurrence, not a new Lean theorem or a resolution of #746. It improves the coefficient in the depth-free sublinear-valuation obstruction from 1 to 2. In particular it is stronger than the bounded-valuation triple estimate. All same-level depths, including the final even depth, remain unrestricted.

Consider a family of genuine even-entry histories at levels J tending to infinity. After the first odd exit let there be r further odd exits, with total additional valuation V = sum t_i. If V=o(J), a fatal direct or adjacent-even ending necessarily satisfies

    liminf (r log_2 J)/J >= 2.

For a successful closing even exit the same conclusion holds when r>=2 and J avoids the four sparse exceptional families in PrimaryRestartLevels.md. At exceptional J, in the range r log_2 J <= (2-delta)J for fixed delta>0, the closing even depth n must satisfy

    n >= J - (r/2) log_2 J - o(J).

These are uniform necessary conditions on genuine histories, not claims about the actual root orbit's asymptotic valuations.

## Exact input

Use the signed decomposition x_i=A_i C_i+b_i, with A_i a power of two, v_i=2k_i+5, B_i=|b_i|+v_i. The first-odd bounds from DepthFreePrecision.md and DepthFreeSource.lean are

    A_0 >= 2^J/(J+2)^2,   B_0 <= 4(J+2)^2.

Write U=2L+5 for the final odd-child seam, M=2U+1. For a represented additional odd transition put s_i=3^(t_i+1), a_i*=2^(t_i+1), and

    g_i = A_i B_(i+1)/(s_i A_(i+1) B_i).

The signed propagation gives g_i<=M. Primary restarts have g_i<=1 (HighLossTriple.md); secondary cancellation instead requires A_i<=B_i s_i. In an ordinary transition W_i=2^w_i, q_i=(b_i-v_i)/W_i is a nonzero signed integer, and

    b_(i+1) = (s_i/a_i*)(v_i+q_i),
    g_i = W_i (|v_i+q_i|+(a_i*/s_i)v_(i+1))/B_i
        <= 1+2U/|q_i|.

Thus if g_i>=X>=2, then |q_i|<=4U/X. If U<=2v_0, then B_i>=U/2, and g_i>=2 implies g_i<=8W_i. These estimates also apply to any represented prefix with the same final U.

For consecutive ordinary transitions the identity below follows by subtracting v_(i+1)=v_i+2d_i from the exact b recurrence:

    a_i* W_(i+1) q_(i+1)
       = (s_i-a_i*)v_i+s_i q_i-2a_i*d_i,
    1<=d_i=k_(i+1)-k_i<=t_i+2.

## Finite packing lemma

Assume U<=2v_0. Let X,Y>=2, T>=0, S=3^(T+1), and suppose

    Y>=64S,
    8SU/X+2S(T+2)<=Y/32.

In any represented prefix the number of indices i with

    g_i>=X,  g_(i+1)>=Y,  t_i<=T

is at most

    (T+1)(1+ceil(64SU/Y))(1+floor(4SU/X+S(T+2))).

Proof: both transitions at each selected index are ordinary. Partition indices by t_i and by the half-open bin of v_i of width Y/(64S). Take i<j in the same class. The coefficients a=a_i*=a_j*, s=s_i=s_j and c=s-a>=1 agree. Subtract the exact consecutive-transition identities:

    a(W_(j+1)q_(j+1)-W_(i+1)q_(i+1))
      = R = c(v_j-v_i)+s(q_j-q_i)-2a(d_j-d_i).

The left side is divisible by min(W_(j+1),W_(i+1)), a power of two at least Y/8. The bin condition gives c(v_j-v_i)<Y/64, and the remaining two terms have total magnitude at most 8SU/X+2S(T+2)<=Y/32. Hence |R|<Y/8 and R=0. In particular

    v_j-v_i <= 8SU/X+2S(T+2).

Each selected v increases by at least 2, so the occupancy of any class is at most 1+floor(4SU/X+S(T+2)). The number of bins intersecting [0,U] is at most 1+ceil(64SU/Y). Multiply by T+1. This is packing across arbitrarily separated indices, not just within consecutive triples. The proof does not assume that the following transitions share their valuations.

## Uniform asymptotic loss budget

It suffices to study subsequences with r<=C J/log_2 J for constant C. The first level k_0 is at most J+log_2(J+2)+2, and every further odd increment is at most t_i+2. With V=o(J), L=J+o(J), U=Theta(J), and U<=2v_0 eventually.

Set T=ceil(sqrt(V/J+1/log_2 J)*log_2 J). Then T=o(log U), S=U^o(1), and the number of indices with t_i>T is at most V/(T+1)=o(J/log J). For constants alpha,beta in (0,1] with alpha+beta>=1+epsilon, take X=U^alpha, Y=U^beta. Eventually the finite packing hypotheses hold. Its upper bound is O(U^(2-alpha-beta+o(1)))=o(J/log J), uniformly over all represented prefixes.

Put lambda_i=log_U(max(1,g_i)). Then 0<=lambda_i<=1+O(1/log U). For any fixed epsilon>0, a pair with lambda_i+lambda_(i+1)>1+epsilon is covered by one of finitely many constant threshold pairs alpha,beta in (0,1], alpha+beta>=1+epsilon/2: round down on a grid of sufficiently small mesh and cap at 1. Both coordinates are bounded away from zero in such a pair. The preceding lemma, together with the high-t count, shows that only o(J/log J) pairs are exceptional. Summing the adjacent-pair estimates and allowing O(1) endpoints gives, uniformly in represented prefix length p<=r,

    sum_(i<p) lambda_i <= (1+epsilon)p/2 + o(J/log J).

Since log_2 U=log_2 J+O(1), the valuations contribute at most (V+p)log_2 3=o(J), and epsilon is arbitrary, this proves

    log_2 prod_(i<p) (s_i g_i) <= (p/2)log_2 J+o(J).       (P)

Uniformity means the error divided by J tends to zero even if a different represented prefix is chosen at every J. For fixed epsilon the bound on that limsup is epsilon C/2; then take epsilon to zero.

## Bootstrap and terminal applications

Suppose along a subsequence r log_2 J<=(2-delta)J for fixed delta>0. Begin with the first-odd decomposition; at every represented prefix the exact ratio telescopes:

    A_p/B_p = (A_0/B_0)/prod_(i<p)(s_i g_i).

By (P), log_2(A_p/B_p)>=delta J/2-o(J), so the strict signed guard A_p>B_p(2U+1) holds at each represented prefix. It holds initially as well. A secondary cancellation cannot interrupt propagation: it requires A_p/B_p<=s_p, whose binary logarithm is at most (V+1)log_2 3=o(J). Therefore induction constructs all representations; the loss estimate never presupposes a guard beyond the prefix already constructed.

At the final child, the source-certified signed terminal guard excludes both direct fatality and adjacent-even fatality. This contradicts the assumed subsequence, proving the coefficient 2 for fatal histories.

For the successful-even variant use the sparse primary-restart classification of PrimaryRestartLevels.md: outside its exceptional J set no primary restart can occur while guarded. The positive initial residue and ordinary propagation imply b_r>v_r for r>=2 (LongOddEvenReturn.md). The guarded successful-even resonance instead requires b_r=v_r, a contradiction. At exceptional J, the signed successful-even lemma gives A_r<=2^n(2v_r), B_r=2v_r, hence A_0<=2^n B_0 prod(s_i g_i). Insert (P) and the first-odd bounds to obtain the asserted closing-depth lower bound.

## Consequence for research

The previous depth-free loss estimate bounded each normalized loss individually by O(J); global packing reduces its average binary logarithm to at most (1/2)log_2 J when V=o(J) and the number of exits is on the relevant J/log J scale. No density or independence assumption is used. It is not yet a root exclusion, since we have not proved that genuine root histories satisfy the requisite short exit window or sublinear valuation budget. The sharpness of the constant 2 is not established. The finite packing lemma is a candidate for later formalization; the asymptotic argument is currently paper-level.
