# F321 dyadic-window affine batching

## Claim and limits

A finite sequence of complete F321 small-second-boundary epochs can be certified from a high-bit interval of its initial shifted first counter. Every branch comparison is exact on the entire interval, and its resulting positive affine map is then evaluated at the full, unrounded integer. Nested windows and balanced composition reduce large-integer arithmetic substantially. This is a new evaluator of the authentic counter orbit, **not an infinite-orbit decision**, a primitive-step certificate or a global Cover.

The underlying relation is the unchanged [SourceCounter.lean](../agent31-f321-bulk/SourceCounter.lean). Reuse [AnchorAffineChart.lean](../agent2-f321-anchor-chart/AnchorAffineChart.lean) and [ResetHistoryAffine.lean](../agent31-f321-reset-history/ResetHistoryAffine.lean) for exact source guards and affine composition; the new part is the dyadic window representation, exact endpoint certification, outward-rounded image bounds and balanced execution without expanding the full input at every epoch.

## Exact algorithm and proof

Let U=a+2, V=d+3, X=U+V, and c=d at a small boundary. The first step from (1,1) is Equal to (6,1), i.e. (U,c)=(8,1). All subsequent small-boundary U are even. Fix integer scale s>=0 and 2<=lo<=hi. A window represents every even U satisfying lo*2^s <= U <= hi*2^s. We seek a map g*U+b*2^s+l with g>0 and fixed output phase c', source step count and number of complete epochs.

Use the exact predicate ge(A,b,t,s) iff A>=ceil((t-b)/2^s), equivalent to A*2^s+b>=t; signed floor/ceiling are essential. Put v=c+3. If h>=s, all inputs have exactly h leading High moves whenever

    hi*2^s+v+h <= 2*v*2^h,
    lo*2^s+v+h-1 >= v*2^h+1  (if h>0).

For any fixed input, the High guard gap after j High moves is U+v+j-2*v*2^j, strictly decreasing in j, so the final and penultimate tests suffice. Failure to find a common h simply rejects the window. After this block the chart has X=U+C, V=-Q*U+B*2^s+l, with C=v+h, Q=l=0, B=v*2^(h-s). Track the two high parts lv=B-Q*hi and hv=B-Q*lo. Every Q is nonnegative. High throughout the window iff

    ge(lo-2*hv,C-2*l,1,s).

Far throughout iff ge(4*lv-3*hi,4*l-3*C,-2,s). These are minima of the exact source guard margins. Apply H by doubling Q,B,l,lv,hv and adding one to C; apply F by Q'=4Q+3, B'=4B, l'=4l-3C+6, lv'=4lv-3hi, hv'=4hv-3lo, C'=C+6. This is the existing chart recurrence in split high/low coordinates. After F, if the whole new V is >=6, continue; if it is exactly 4 or 5 throughout, return the map X-V and the corresponding small phase; otherwise reject. Thus the number of counted epochs is the number of actual returns to d in {1,2}, including Far-to-small, not the number of non-High moves.

Middle throughout iff both ge(2lv-hi,2l-C,2,s) and ge(3lo-4hv,3C-4l,3,s). Its exact output is U'=4(X-V), phase 1+(C mod2) since all input U are even. Equal throughout iff X-2V=-1 at both extrema, giving U'=2(X-V)+2, phase 1. The source guards are exclusive and these updates preserve even U. A possible terminal or mixed branch never produces a claimed success. The interior cap is fail-closed, not a purported upper bound. The independent literal-coordinate fallback uses exact bulk High and individual Far moves, and explicitly reports a terminal.

For a successful map f=(g,b,l), outward image bounds are

    lo'=g*lo+b+floor(l/2^s),
    hi'=g*hi+b+ceil(l/2^s).

Thus every exact image lies in [lo'*2^s,hi'*2^s]. A child window may coarsen by t additional bits via (floor(lo/2^t),ceil(hi/2^t),s+t); it contains the parent. Convert its successful map back by replacing b with b*2^t. Composition on the same grid is exact:

    f2 o f1 = (g2*g1, g2*b1+b2, g2*l1+l2).

Add both counts and propagate phase. Induction over the binary recursion tree proves soundness for every returned batch. No rounded approximation is ever installed as the actual state. The final map is evaluated at the exact U once; failure retries at more precision or uses the exact single-epoch evaluator. These arguments prove arithmetic soundness at paper level; the executable is not a Lean certificate. The new [WindowBatch.lean](WindowBatch.lean) encodes the dyadic window, exact composition and complete-history certificate; source-closure verification is pending.

## Reproduce

    g++ -O3 -std=c++17 batch.cpp -lgmpxx -lgmp -o batch
    ./batch --test
    ./batch -n 100000 --output u100k.bin
    ./batch -n 1000000 --output u1m.bin
    sha256sum u100k.bin u1m.bin

Tested C++ source Git blob 30aa734e2fd0ecfd9f7af1aed02e111c46868474. C++ tests passed 5,000 literal-vs-bulk random small starts, 9,540 accepted windows (460 conservative rejections) with endpoint/interior checks, and successful random multi-epoch batches; exact equality also checked at 100, 1,000 and 10,000 authentic returns. An independently implemented Python integer version matched the literal bulk baseline through 100,000 returns and the GMP implementation through one million. The count includes the initial Equal. The binary output is the positive shifted first counter U, unsigned minimal big-endian bytes.

| Small-boundary returns | Exact source transitions | U bits | Phase | SHA256(U bytes) |
|---:|---:|---:|---:|---|
|100,000|2,925,330,379|58,515|2|2009f32edfa635ff26c6c5ab1c460171a33b375fea03e14a9cd52b97d104e0a8|
|1,000,000|291,633,621,885|583,167|2|e339762f6c6618342e1a730fb35dcd91cce6832b7e86e1f51c0ad41ecb786346|
|100,000,000|2,913,142,894,611,990|58,262,855|2|5f1d54da33f651aa9e4a3e8015f5fd5c13df1400ef62fceec3c4040c503a3059|

None of the three runs encountered a halt. The 100-million-return run took 321 seconds, with 619 successful batches, 74 fallback epochs, zero child retries. Reproduce with `./batch -n 100000000 --report 15 --output u100m.bin`. The terminal parameter cutoff is now 2^58262853, conditional on the exact arithmetic computation. The C++ million run took 2.4s locally, with 408 accepted batches, 74 fallback epochs, zero child retries. Timing is hardware-dependent; no unconditional asymptotic speed bound is claimed. Long root traces and symbolic prefix/guard intersection are now practical; finite trace rank alone does not establish BB(6). For a trace reaching an anchor of b-bit U, strict increase of a+d implies that every later terminal parameter d is at least 2^(b-2) when c>=1: a+d=U+c-2>=2^(b-1)-1, and a terminal has sum 2d+1. A separate exact primitive clock and the accepted source-to-machine bridge are required for an original-machine score.
