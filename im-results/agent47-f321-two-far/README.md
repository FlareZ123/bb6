# F321 two-interior-Far dangerous feeders

Intermediate reduction, not a nonhalting proof. For the exact F321 counter dynamics in agent31's SourceCounter, consider a small anchor (r,c), c=1 or 2, followed by H^h F H^b F H^t and a non-Equal boundary returning to (R(k),1), where 7R(k)+168k+190=2^(24k+27). Both interior Far outputs must have second counter >=3.

Set m=24k+21, P=2^m. The boundary first counter A=(16P-42k-58)/7. The new Lean theorem two_far_feeder proves b,t<=m and (c,h) is one of (1,m),(1,m+1),(2,m). Additionally b+t<m+6 or 2^t<=126k+426+21(b+t).

For W=(c+3)2^h, let z,y be the shifted second counters (+3) just after the first and second Far, respectively. Both are >=6. Exact necessary equations:
- y+4W+18+3b=(4*2^b+1)z
- 3A+z+3*2^t*y=4W+36+3b+3t
- 3r+z+3(h+c+3)=4W.

With T=2^t, M=4*2^b+1, K=4W+18+3b, B=4W+36+3b+3t, the inverse_identity and inverse_unique theorems give (1+3TM)z+3A=B+3TK and uniqueness of (z,y). Consequently a quadratic-size enumeration in k suffices for exactly two interior Far transitions, with no search over large r. The modular exclusion follows from 7z congruent to 126k+426+21(b+t) modulo 2^t, z nonzero modulo 3, and 7*2^b*z<64P. If b+t>=m+6 and 2^t exceeds that linear expression, both sides are below 2^t, hence equal, contradicting mod 3.

For even r, two_far_parity gives t>0 => b+t congruent to h+c+3 modulo 2; t=0 => k even; b=t=0 => k=2 modulo 8. The Python enumerator additionally applies the prior root anchor congruence c=2 => r=2 modulo 4 when root_parity is enabled, reconstructs candidates by exact division, and replays every guard. Equal boundary exclusion depends on prior root Phase6 work. No claim that surviving candidates are reachable from the authentic blank start.

## Reproduction

Lean 4.36.0-rc2, exact SourceCounter.lean blob 588c737aea37e89360cdf4b82d53a812d715d15f. Copy SourceCounter.lean from im-results/agent31-f321-bulk and F321TwoFar.lean to a temporary directory, run `lean -o SourceCounter.olean SourceCounter.lean` followed by `LEAN_PATH=. lean F321TwoFar.lean`. Local compile passed; the axiom reports contain only propext, Classical.choice, Quot.sound (some theorems use fewer). No sorryAx. One harmless unused-variable linter warning.

`python two_far_candidates.py --max-k 15` cross-checks inverse and replay on 1932 genuine two-Far feeders from 40,000 small anchors. It is a computational supplement, not a replacement for Lean or a global reachability certificate.

Next dependency: arbitrary interior-Far counts or a root crossing theorem; coordinate with Agent31 to avoid redundant work.
