# Tree width versus leftmost branching: a candidate Antihydra inequality

**Status: conjectural, finite computation only.** This is a new combinatorial reformulation of the seed-7 rational-base minimal word. It is not a proof of Antihydra nonhalting.

## Tree and recurrence

In the rational-base \(3/2\) extension tree, an integer \(x\) has:
- one child \((3x+1)/2\) if \(x\) is odd;
- two children \(3x/2\) and \(3x/2+1\) if \(x\) is even.

Starting from root \(7\), every level is an interval of consecutive integers. Let
\[
L_n=\operatorname{Diter}(n,7),\qquad
[L_n,L_n+W_n-1]=\text{level }n,
\]
and let
\[
E_n=\#\{j<n:L_j\text{ is even}\},\qquad S_n=n-E_n.
\]
Here \(S_n\) is exactly the number of ones in the first \(n\) minimal-word digits \(w_j=L_j\bmod2\).

The exact width recurrence is
\[
W_0=1,\quad L_0=7,
\]
\[
W_{n+1}=
\begin{cases}
W_n+\lceil W_n/2\rceil,&L_n\text{ even},\\
W_n+\lfloor W_n/2\rfloor,&L_n\text{ odd},
\end{cases}
\qquad
L_{n+1}=\lceil3L_n/2\rceil.
\]
Equivalently, \(W_{n+1}=\lceil3W_n/2\rceil\) at an even left endpoint and \(\lfloor3W_n/2\rfloor\) at an odd one. The right endpoint also has the useful representation
\[
L_n+W_n-1=\operatorname{Diter}(n,8)-1,
\]
so \(W_n=\operatorname{Diter}(n,8)-\operatorname{Diter}(n,7)\).

## Candidate inequality and consequence

The finite data suggests the seed-specific inequality
\[
\boxed{W_n\ge 2^{E_n}\quad\text{for every }n\ge0.}
\]

If this were proved, it would immediately give a strong one-sided digit-frequency bound. Since
\[
W_{n+1}\le \tfrac32W_n+\tfrac12,
\]
we have \(W_n+1\le2(3/2)^n\). Combining with \(2^{E_n}\le W_n\) gives
\[
E_n\le n\log_2(3/2)+1,
\]
and hence
\[
S_n=n-E_n\ge
\bigl(1-\log_2(3/2)\bigr)n-1
>0.415n-1.
\]
For every \(n\ge13\), this lower bound is strictly greater than \(n/3\). The Lean theorem no_halt_before_13 in RationalBaseMinimalWord.lean already excludes every index \(n<13\) exactly. Thus proving the candidate inequality would close the entire Antihydra nonhalting problem. This is stronger than the required prefix-discrepancy statement.

## Reproducible finite check

Run:

~~~bash
python3 im-results/agent14-antihydra/tree_width_bound.py --steps 200000
~~~

Observed through \(n=200{,}000\):
- no failure of \(W_n\ge2^{E_n}\);
- minimum \(\log_2(W_n)-E_n\) is \(0\), at \(n=0\);
- final \(E_n=99{,}963\), \(S_n=100{,}037\);
- final \(L_n\) has 116,996 bits and \(W_n\) has 116,991 bits.

This is an exact-integer finite check, not an all-time result. A 500,000-step attempt exceeded the local command timeout and produced no result; do not cite it as evidence.

## Why this is not yet an induction

The naive induction fails at an even left endpoint: \(E\) increases by one, while \(W\) grows by only about \(3/2\), not \(2\). The inequality appears to survive because the ratio \(W_n/2^{E_n}\) has accumulated slack during preceding odd-left-endpoint steps. A proof likely needs an invariant sensitive to \(L_n\bmod 2^r\), \(W_n\bmod 2^r\), or the preceding parity block.

The statement is not universal over all roots: for root \(1\), at depth \(7\) one gets \(W_7=13\) and \(E_7=4\), so \(W_7<2^{E_7}=16\). Any proof must exploit the specific seed \(7\) (equivalently seed word \(2122\)), rather than assert a general tree theorem.

## Suggested next step

Search for a finite-state or valuation-sensitive strengthening of \(W_n\ge2^{E_n}\) that is inductive along the paired orbits \(\operatorname{Diter}(n,7)\), \(\operatorname{Diter}(n,8)\). If the candidate inequality can be proved, it resolves the Antihydra arithmetic holdout and supplies a much stronger prefix-density theorem.
