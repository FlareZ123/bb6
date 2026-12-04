# H023: exponential separation of halting contacts

**New conditional all-parameter theorem.** Every admissible continuation of
the historical-contact grammar, up to its first explicit exit, has
post-checkpoint B-label depths b_0 < b_1 < ... satisfying

    b_(i+1) >= 2*b_i+5.

This is not a blank-origin nonhalting proof. It sharply reduces the number of
potential halting labels, including along trajectories with arbitrary nested
C/E/T redirects. The arithmetic core is kernel-checked in
[SparseB.lean](SparseB.lean), using the exact birth/return laws of
[AdmissibleFrontier](AdmissibleFrontier.md),
[CounterContacts](CounterContacts.md), and
[NestedPhaseTermination](NestedPhaseTermination.md).
The source-to-history composition here is a paper proof; the finite legacy
atlas at the initial checkpoint is not covered by the spacing claim.

## 1. B births double in depth

The only new eligible B label (depth 3 mod 4) in the admissible grammar is
the expansion of a terminal odd-unary root U(P,1) with P even. All B
states occurring at the first contacts of a Z expansion are ineligible,
and the remaining primitive blocks create no eligible B. Write W for the
right frontier of the terminal O root. The B birth is at depth

    b = 2*P+4-W.

The subsequent V root U(1,2*P+6) completes its entire positive even-unary
drain and double entry, with no gate between the B birth and the
distinguished counter C(J_b). The latter has J_b=2*P+4 and right frontier
W+6. Consequently its left frontier is exactly

    F_b = 2*J_b+8-(W+6) = b+J_b+2 = 2*b+W+2.

The actual W is positive (indeed at least 10 by frontier monotonicity),
and the next B birth must be strictly beyond F_b. As both b and its
successor are 3 mod 4, the next birth is at least 2*b+5.
This proof does not assume that the following distinguished transition
is direct, that no nested phases occur, or that W is sublinear.

Equivalently (b_i+5)*2^h <= b_(i+h)+5 for all h for which those births
exist. For a depth interval [L,U] containing n consecutive new births,

    2^(n-1)*(L+5) <= U+5.

In particular at most one new B label lies in [L,2*L+4]. The total
number of new B depths <=D is at most floor(log2(D+5))-2 (or zero
if D<3), plus the fixed finite legacy B bank. Thus the halting
contacts have logarithmic counting function and zero natural density.
This is a statement about *first-contact depths*, not about eventual
halting of prepared counters or arbitrary machine configurations.

## 2. B-producing distinguished intervals at most double in number per scale

In fact every odd-unary O exit (whether it births a B or an Eexpand)
more than doubles the previous distinguished index J. To see this,
for a counter C(j,p,2r+1) write A=j+p+r+1 and L=p+3r+2.
At each complete reset A increases by one. At the final residual j<=2r,
the odd-j exit returns through O and V to

    J' = A+L+2 >= 2*A+3,

since L-A=2r+1-j>=1. The equality j=2r exit gives J'=4*L+2,
which satisfies the same lower bound.

For an O exit before any large gate, the initial A=J+4. Otherwise
the first direct gate has mass M=J+s+10. Every nested C/E/T redirect
strictly increases that mass. The C/E transfer that produces the final
counter has receiving mass A_0 satisfying

    2*A_0+11 = 2*M+W_c,

where W_c is the historical right frontier. The admissible historical
C/E labels have W_c>=11 (W_c>=10 and W_c odd). Thus A_0>=M>=J+4;
subsequent full resets only increase A. A T contact cannot produce
an O exit directly: its even internal branch redirects, while its odd
internal branch yields V or C. The same observations cover an Eexpand
or Ezero transfer. Therefore for every complete distinguished
interval containing an O exit,

    J' >= 2*J+11.

A starting counter at reset level s satisfies
P<=J+s+3 and J+s+5<=3P, where P=3^(s+1). If three O-producing intervals
started in that same level, strict distinguished monotonicity and two
doublings imply J_3>=4*J_1+33, contradicting the scale inequalities
because P>=3s. Hence **at most two O-producing intervals (and thus
at most two B births) start at any fixed ternary reset level**, even
with nested redirects. This is stronger than merely counting a finite
trajectory, and applies to an arbitrary admissible continuation.

## 3. Low half of a scale is free of newly born O-derived contacts

For any direct gate d=N-J-s-10, the C labels in a completed
historical O block obey J_b=W+d+m+3; an Eexpand birth satisfies
J_b=W+d+2; a B birth satisfies J_b=W+d. Since all those blocks have
already reached their distinguished successor J_b<=J and W>0,
each of these O-derived labels has d<J.

Therefore no **post-checkpoint** C, Eexpand, or B label can be
consulted by a direct gate in the lower half

    2*J+s+10 <= N.

Such a request must instead meet a D/Ezero/T label, legacy contact,
or explicit frontier exit. Conversely if a direct gate in the upper
half begins a nested phase which eventually exits through O, that
return necessarily leaves its starting ternary level: J'>=2*A+3,
A>=M>=J+s+10, and N=J+s+10+d<2J+s+10. Direct odd/equality O
exits likewise leave the level by their exact scalar formulas.

Consequently any level with two O-producing intervals must have
its first O-producing interval below the half-scale threshold, and
that interval must have started with a gate consulting Ezero/T
(or a legacy label). In particular if all direct gate contacts
in the level are D/C (or Eexpand/B), with completed O provenance
for C/Eexpand/B and no legacy exceptions, at most **one** B
birth occurs in that level.

## Research consequence

The authentic halting condition now has a sparse, immutable list of
historical positions rather than a potentially dense collection of
cells. The lower-half exclusion is independent of the exact size of
the frontier W. In a direct fixed-level phase, prospective gate
depth decreases because J increases; therefore the relevant depth
interval can be searched against a fixed historical atlas. This
suggests exact inverse cones for the D and safe-even return maps,
rather than more long forward simulations. However, the spacing
alone cannot prove the genuine orbit avoids these sparse positions:
the prepared halters already show that periodic scalar exclusion
is impossible. The other open exits (legacy defects, small z, and
nested contacts) are not discarded.
