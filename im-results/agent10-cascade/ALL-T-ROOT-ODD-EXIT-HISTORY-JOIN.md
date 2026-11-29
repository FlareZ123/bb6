# All-t fatal candidates: exact join to the preceding blank-root level entry

**Status:** exact all-index necessary conditions for a root-authentic odd reset at level (K\ge2). This is not an all-time exclusion. It supplements [ADJACENT-EVEN-FATAL-ODDPART.md](ADJACENT-EVEN-FATAL-ODDPART.md), which already records the all-(t) direct fatal equation and the general one-even-exit equation.

## Current odd exit, with no restriction on (t)

Let (H) be the actual blank-root entry height at level (K), put (p=2^K), and define its entry deficit
[
D_0=8p+K-H.
]
The level-entry band gives
[
2K+6\le D_0\le4p+2K+4.
]

Suppose (m\ge0) same-level even resets occur before the next odd reset, and let (h) be the state immediately before that odd reset. Each same-level even reset halves the level deficit, so
[
D_0=2^mD,\qquad D=8p+K-h,
]
where (D) is odd. The odd-reset source parameter is
[
P=4p+\frac{h+K+5}{2}=2^td,
\qquad d\text{ odd},
]
and its source band is
[
6p+1\le2^td\le8p-1.
]
Eliminating (h) gives the exact terminal-deficit identity
[
oxed{D=16p+2K+5-2^{t+1}d.} \tag{1}
]

From the current source band, (D\ge2K+7); combining this with the entry-deficit upper bound and (D_0=2^mD) gives the all-valuation reset-count bound
\[
\boxed{2^m(2K+7)\le4p+2K+4.}
\]
The odd-reset child has (x=2u+5=3^{t+1}d). Thus the same source tuple must satisfy one of the already established fatal equations:

- direct odd-output fatality: (x=G(n)=8\cdot2^n-2n-3);
- one-even-exit fatality at child level (L): (x+2^{r+1}(4L+10)=16\cdot2^L+2L+5).

No valuation cutoff for (t\ge2) is assumed here.

## The entry into level (K) has exactly two parent types

The preceding level entry (H) is either an odd-reset output from some (k<K), or an even-reset output from level (K-1). The two cases give different exact history joins.

### A. Odd-reset parent from level (k<K)

Write the incoming reset as
[
2H+5=3^{s+1}d_0,\
qquad P_0=2^sd_0,
]
where (s\ge0), (d_0) is odd, and the previous source band is
[
6\cdot2^k+1\le P_0\le8\cdot2^k-1.
]
Since (H=8p+K-2^mD), the entry equation becomes
[
oxed{
3^{s+1}d_0
=16p+2K+5-2^{m+1}D.
} \tag{2}
]
Together with (1), this is a two-consecutive-odd-reset identity valid for every current valuation (t):
[
3^{s+1}d_0
=16p+2K+5
-2^{m+1}\bigl(16p+2K+5-2^{t+1}d\bigr).
\tag{3}
]

The predecessor source state is also fixed once (P_0) and (k) are fixed:
[
u_0=2P_0-8\cdot2^k-k-5.
]
Its terminal deficit at level (k) is the odd integer
[
R_0=8\cdot2^k+k-u_0
=16\cdot2^k+2k+5-2P_0.
]
If (H_k) is the actual blank-root entry at level (k), and (m_0) same-level even resets lead to (u_0), then root reachability requires
[
oxed{
8\cdot2^k+k-H_k=2^{m_0}R_0.
} \tag{4}
]
Thus the fatal source fixes a specific candidate predecessor source and an exact odd-part requirement on the actual earlier root entry.

### B. Even-reset parent from level (K-1)

Let (r_0) be the level-((K-1)) deficit after the final even reset that produces (H). The source state of that final even reset is
[
u=4p+K-1-2r_0,
]
and its child is
[
H=4p+K-1-r_0.
]
Consequently
[
D_0=8p+K-H=4p+1+r_0.
]
Combining with (D_0=2^mD) gives the exact alternative join
[
oxed{
r_0=2^mD-4p-1
=2^m\bigl(16p+2K+5-2^{t+1}d\bigr)-4p-1.
} \tag{5}
]

The source state (u) must itself lie in the level-((K-1)) entry band
[
2p-K-3\le u\le4p-K-5,
]
which is equivalent to
[
oxed{K+2\le r_0\le p+K+1.} \tag{6}
]
The child (H) must also lie in the level-(K) entry band (4p-K-4\\le H\\le8p-K-6). Substituting (H=4p+K-1-r_0) tightens the combined range to \\(K+2\\le r_0\\le2K+3\\).\n\nThe tightened range also gives a much sharper current-source band in this parent case. Since
\[
D_0=4p+1+r_0\in[4p+K+3,\,4p+2K+4],
\qquad D_0=2^mD,
\]
and (P=8p+K+(5-D)/2), every even-parent fatal candidate must satisfy
\[
\boxed{
8p+K+\frac52-\frac{4p+2K+4}{2^{m+1}}
\le P\le
8p+K+\frac52-\frac{4p+K+3}{2^{m+1}}.
}
\tag{7}
\]
Thus, once the entry parent is known to be even, the generic ([6p+1,8p-1]) source band can be replaced by this narrow (K,m)-dependent interval. The child value (x=3(3/2)^tP) must then intersect the direct or one-even-exit fatal equation. This remains valid for every (t\ge0). The interval width is exactly \((K+1)/2^{m+1}\). Hence, whenever \(2^{m+1}>K+1\), it contains at most one integer \(P\); for fixed \((K,m)\), the even-parent source parameter is then unique if it exists, and its 2-adic valuation fixes \(t\). Equivalently, \(D_0=2^mD\) with \(D\) odd forces \(D_0\equiv2^m\pmod{2^{m+1}}\); since the admissible \(D_0\)-interval has width \(K+1\), this congruence gives at most one possible entry deficit whenever \(2^{m+1}>K+1\).

If (m_0\ge0) same-level even resets precede the final even exit at level (K-1), the actual level-((K-1)) entry deficit must equal (2^{m_0+1}r_0). In particular it lies in
[
2K+4\le2^{m_0+1}r_0\le2p+2K+2.
]

This even-parent case also composes with Agent 7's source-checked [\`SweepAlternatingExits.lean\`](../agent7-746-bitsweep/SweepAlternatingExits.lean): for every \(j\ge8\), an even entry into level \(j\), followed by any finite number of genuine same-level resets, cannot be followed by an even exit \(j\to j+1\) ([original-source CI 42564354336](https://github.com/FlareZ123/bb6/actions/runs/42564354336)). Consequently, if the present level \(K\ge9\) has an even-reset parent from \(K-1\), then the entry into \(K-1\) must have been an odd-reset parent; otherwise the two consecutive even exits are forbidden. This rules out high-level \(E\to E\) parent transitions, not isolated even exits after odd entries.

These two parent types are exhaustive for (K\ge2): an even reset can raise the first-failure level by at most one, so an even reset that enters a new level (K) must come from (K-1), while an odd reset may enter any higher level.

## Why this is useful

The all-(t) fatal search is not just the current source equation plus a generic band. Every authentic candidate must also satisfy either the odd-parent join (2)–(4) or the even-parent join (5)–(6). In the (t=1), (K\bmod6\in\{2,3\}) Q-parent branch, the existing root theorem excludes parent type B, and the earlier [incoming-level-gap squeeze](T1-Q-PARENT-INCOMING-LEVEL-GAP.md) sharpens type A to at most one or two predecessor levels.

For general (t\ge2), both parent types remain live. The next exact task is to combine the fatal target equation with (2)–(6) and the *actual* root-entry history, or exhibit an authentic tuple satisfying all of them. The identities alone do not prove nonhalting.
