# t=1 Q-parent: exact incoming-level-gap squeeze

**Status:** new all-index necessary condition for a hypothetical authentic blank-root t=1 Q-parent fatal hit. It does not prove that such a hit is impossible.

This supplements [ONE-EVEN-Q-ENTRY-SELECTOR.md](../agent7-746-even-parent/ONE-EVEN-Q-ENTRY-SELECTOR.md) and the source-connected t=1 reduction in [T1QParentFatal.lean](T1QParentFatal.lean). The point is to retain the *previous* authentic odd reset's source band, rather than stopping at the 3-adic selector for the current entry.

## Setup

Write (p=2^K), (c=2K+7), with (K\ge10). Suppose a root-authentic level-(K) entry (h_0) gives a t=1 Q-parent match after (m\in\{0,1\}) same-level even resets. Let (h) be the state immediately before the current odd reset. Thus
[
h=h_0\quad(m=0),\qquad
h=4p+\frac{h_0+K}{2}\quad(m=1).
]

The t=1 source parameter is
[
P=4p+\frac{h+K}{2}+3,
\qquad 6p+1\le P\le8p-1.
]
The exact Q-parent fatal condition is
[
B=112p-2K-34-18h=c\,2^{j+4}
\quad(j\ge0).
]
In particular (B>0), hence
[
18h<112p-2K-34. \tag{1}
]

For (K\ge10), the authentic level entry is an odd-reset output from some earlier level (k_0<K) (the even-predecessor-from-(K-1) case is excluded by the existing root t=1 theorem). Write that incoming reset as
[
2h_0+5=3^{s+1}d_0,\
qquad P_0=2^s d_0,
\]
where (s\ge0), (d_0) is odd, and (P_0) is its source parameter at level (k_0):
[
6\,2^{k_0}+1\le P_0\le8\,2^{k_0}-1.
\]
Put (d=K-k_0\ge1). Eliminating (d_0) gives the useful identity
[
P_0=\frac{2^s(18h_0+45)}{3^{s+3}}. \tag{2}
]

## Exact squeeze

The current source band gives
[
4p-K-4\le h\le8p-K-8.
\]
Combining this with (1) and the relation between (h,h_0) yields:

- If (m=0), then
[
72p-18K-27\le18h_0+45\le112p-2K+10. \tag{3}
]
- If (m=1), then
[
72p-18K-27\le18h_0+45\le80p-22K-25. \tag{4}
]

Using (2), and (p=2^K), define
[
L_K=\frac{72p-18K-27}{27p}
=\frac83-\frac{2K+3}{3p}.
]
For every (K\ge10), (L_K>53/20). The upper factors in (3) and (4) are respectively strictly below (112/27) and (80/27). Therefore
[
\begin{array}{ll}
m=0:&
\displaystyle \frac{81}{56}\left(\frac32\right)^s
<2^d<
\frac{160}{53}\left(\frac32\right)^s,\\[1.1em]
m=1:&
\displaystyle \frac{81}{40}\left(\frac32\right)^s
<2^d<
\frac{160}{53}\left(\frac32\right)^s.
\end{array} \tag{5}
]

The constants are strict: (6/(112/27)=81/56), (6/(80/27)=81/40), and (8/(53/20)=160/53).

## Consequences

1. **One-even-reset case:** the ratio of the upper to lower endpoints in (5) is
[
\frac{160/53}{81/40}=\frac{6400}{4293}<2.
]
Thus, for each fixed incoming exponent (s), there is **at most one** possible predecessor-level gap (d=K-k_0). In particular (s=0,2,4) are impossible: the corresponding intervals contain no integral power of two. For (s=1,3,5,6,8), the squeeze leaves respectively (d=2,3,4,5,6) as the only candidate gap; these are necessary candidates, not sufficient source-band witnesses.

2. **Zero-even-reset case:** the endpoint ratio is
[
\frac{160/53}{81/56}=\frac{8960}{4293}<4.
]
Thus, for each fixed incoming exponent (s), there are **at most two** possible predecessor-level gaps.

This is an exact, root-history-sensitive restriction: a hypothetical t=1 Q-parent match cannot choose its incoming odd-reset level freely. The previous level is forced into one gap in the one-even case, or at most two gaps in the zero-even case, with the gap constrained by the incoming valuation through (5).

## What remains open

The squeeze does not exclude all (s), and it does not show that the root's actual predecessor source parameter fails the exact value in (2). In particular, it does not prove that the odd part of (B/c) is never (1). The unresolved step is to combine (5) with the exact history of the blank-root entry at (k_0), rather than replacing that history by the generic source band. No nonhalting or BB(6) conclusion is claimed.
