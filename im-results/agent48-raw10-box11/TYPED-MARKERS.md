# H013 stable typed markers and fourth overflow

Status: source accepted in Lean 4.36.0-rc2 at 8126c6d7de416876f873358da6bf7a9197007cf8, CI 47497651481; all printed theorem axioms matched the standard axiom gate. No new unconditional Cover row decision.

## Compositional normalization algebra

Let a typed marker P have signature (i,o,m,h) if every m consecutive i-returning D normalizations of an arbitrary good far word, with total primitive clock k, lift to one o-returning D normalization through P with clock h+k, preserving P. A checked finite oracle context is sufficient to prove such a signature; it is not necessary to replay the actual far word. H013TypedMarker.lean establishes:

* If P has type (j,o,m,h) and Q has type (i,j,n,c), PQ has type (i,o,n*m,h+c*m).
* Iterating a marker t times consumes m*t tail calls and contributes h*t primitive overhead.
* For i=C, o=F and a binary word of width w, r actual A pairs at alternating length a advance value by m*b, where b=2^(a+r)-2^a, provided value+m*b<2^w. The exact primitive clock satisfies K+10pop(out)=15r+(21+h+15m)b+10pop(in). Arbitrary good farther suffixes are preserved.

This is a general compositional algebra rather than one macro per observed tape. It can describe markers of arbitrary depth and width. The types of the fourth and fifth observed markers are (C,F,16,855) and (C,F,4,323). Their concrete prefixes are respectively 151014010101401401 and 15101401011401401.

## Fourth-marker overflow

For every n>=0, normalizing the fourth marker followed by 4(00)^(n+2) gives the fifth marker followed by 44400 4^n, at an F frontier in precisely 591+10n primitive steps. The oracle replies are C,E,C,C,C,C, with context cost 501 and tail carry costs 5, 5+10(n+3), 5, 15, 5, 25. Thus a binary word of width n+3 at even maximum becomes width n+4 at value 8.

The full A pair theorem A_fourth_overflow starts with alternating length a and value v, assuming v+16j+2=2^(n+3), j+1+t=2^a and 8+4t<2^(n+4). It ends at alternating length a+1, fifth marker, width n+4, value 8+4t, with exact cost
K+10pop(out)=15+21*2^a+1095j+383t+581+10pop(in).
This composes j ordinary fourth-marker normalizations, the exceptional normalization and t ordinary fifth-marker normalizations; all are F returns, so the existing A_pair_of_FIter theorem closes the real A section.

Example from the finite orbit: A34 has a=3, width 8, value 158. Here n=5,j=6,t=1, so the theorem predicts A36 with a=4,width 9,value 12. This is a parametric local path, not yet an authenticated blank-root proof of A34. The next fifth-marker overflow has a different pending C0 recovery and still needs analysis. Earlier source-accepted section and oracle machinery remain in STREAM-COUNTERS.md.

Preflight: local Lean 4.36.0-rc2 typechecked the complete proof bodies against exact-signature dependency stubs, with three temporary placeholder proofs for ctxEval reductions; those placeholders are **not** in the committed source. The actual CI target checks the full imports and uses kernel decision reduction for those three finite contexts. The actual exact-import source gate is now green.

## Periodic batches and fifth overflow

H013BatchMarker.lean (accepted at ca38aeb1bfc45204d37fa9f93e4b5a57af20b503; run 47498320501) generalizes the stable-marker law to changing prefixes. A batch maps P to Q with m homogeneous inner calls and p homogeneous outer calls and overhead h. Sequential batches add these three numbers; a closed cycle repeated z times multiplies them by z. In particular with C inputs and F outputs, actual A return ranges use p*z=2^(a+r)-2^a, advance the binary value by m*z, and have exact potential K+10pop(out)=15r+21p*z+(h+15m)z+10pop(in). This covers markers that are not stable under a single normalization. The general binary_wrap lemma gives the exact C^j E C^t tail sequence at value 2^w-j-1, and its potential clock is 15(j+t)+5, independent of w.

The sixth observed marker has a four-phase cycle, starting 151014000144014401401. The phases have (inner C calls, primitive overhead) = (0,157),(0,199),(0,157),(2,253), each with one F output. Thus 4 F normalizations consume 2 binary increments with overhead 766, and actual A-pair ranges can use this cycle without enumerating any of the exponentially many calls.

A_fifth_overflow is a width-parametric actual A pair from alternating length 7, fifth marker, value 2^w-52, to alternating length 5, sixth marker, width w+1, value 16. Its exact potential cost is K+10pop(out)=9181+10pop(in). It uses the first 8 F calls, an exceptional 12 right-pair context (19 C, E, 4 C; overhead 2457), and 14 periodic F outputs. The exceptional context changes the alternating prefix length, so an all-F stable-marker approximation would be incorrect. The authentic finite orbit A42 (w=9,v=460) to A44 (w=10,v=16) is an instance. A local signature preflight with temporary evaluator placeholders passed; the committed code has no placeholders. Prior second-overflow source gate passed at 242466ff7b38e505391e9b48c3ea8af88831be3f, run 47497769572.

These are structural local paths, not a closed blank-root nonhalting proof. The sixth cycle's final-phase wrap now has a candidate exceptional context and remains the next bridge.

## Arbitrary-depth ripple counter network

H013Ripple.lean (focused source check pending) explains the later changing markers with one arithmetic law. Define a counter layer as 1 4 bits(bs) 0 T, where the 4 is a fixed low zero bit and bs are the high bits with value x, width n, radix 2^n. Under r F normalization requests the layer passes q=floor((x+r)/2^n) F requests to T, retains its width and delimiter and changes x to (x+r) mod 2^n. Provided the q farther F calls have total clock k, the full layer clock satisfies K+10pop(out)+11q=43r+10pop(in)+k. This includes every local wrap, not merely a bounded phase cycle. On an individual wrap the local clock is 32+10n+k; on a nonwrap with high-bit carry a it is 33+10a.

The carryDemand_flatten theorem proves that a pure chain is equivalent to one concatenated high-bit counter, with carry demand floor((flattenedValue+r)/2^(sum widths)). Actual markers interleave those counters with 10 doublers: a doubler sends 2r requests to the next layer, with overhead 21r. The radix_range theorem therefore handles arbitrary sequences of both kinds of layer, tracking all their values, widths, wraps and exact clock. The final radix_binary_range/A_radix_binary_range connect the network to the last 1+binary counter, and actual consecutive A returns. Only a far-bottom overflow is excluded, not any internal counter wrap. This removes exponentially many periodic phases from the proof obligation.

For example, the sixth marker is 15 followed by a doubler and counter layers with (high width, high value)=(1,1),(1,0),(1,0),(0,0), followed by final 1. The factor 15 is a stable F->F context with overhead 28. The fourth marker consists of 15, interleaved doublers and width-zero counter layers, and final 1. In the finite authentic orbit through A136, all width-growth event marker words from A28 through A124 have a maximal suffix of this radix grammar plus final 1; their remaining left wrappers have length at most eight. This latter observation is exploratory, not a proven invariant. The crucial next step is a compositional treatment of the far-bottom exceptional return (C0) through the radix chain and its small outer wrapper; do not make a universal safety claim from the nonoverflowing network theorem.

## Dyadic demand and exceptional wrap (2026-12-05)

Full source gate for H013Ripple passed at `822642d46f7ef03840058cf423c8337e199ad8fc`, run 47499702675. H013Demand proves that the entire mixed-radix request function is exactly `2^burst * floor((r+offset)/2^period)`, with `offset < 2^period`, by structural recursion, not a fit. The safe input limit for cap bottom calls is `(floor(cap/2^burst)+1)*2^period-1-offset`. With bottom binary value x and width w, cap=`floor((2^w-1-x)/2)`. The maximal ordinary A-pair segment is `log2(safeLimit+2^a)-a`; `A_radix_to_exception` certifies the exact path and clocks through that segment and the next pair violates the ordinary-range premise. This is not a proof the next pair halts. H013Exception proves that a maximal counter's entire width-dependent portion is inert if the final three-zero context returns C or E: output F with prefix `1 4^n P`, cost `18+10n+h+k`, or C0 with prefix `4^(n+1) P`, cost `15+10n+h+k`. The context can consume any mixed trace with that result. A kernel-evaluable table of nine relevant traces, including C0 followed by F/E/F2/C0/C, supplies width-independent cases. Remaining problem: show the actual infinite exceptional trajectory closes under a global grammar; these results alone are not a Cover discharge. Focused source gate pending for these two modules.

H013Demand and H013Exception source gate passed at `8eb6b47291af07be5b04f154622d52837534d022` (run 47500685508). H013Descent now proves temporal additivity of `radixDemand` under RadixUpdate. A network whose next request would exceed the bottom bound actually reaches the bottom D call, carrying the exact real right continuation through each wrapping frame and doubler. Ordinary first children of doublers are skipped via the proved range; only the exceptional branch is descended into. `radix_locate_exception` combines this with the direct maximal ordinary prefix. For positive-width even bottoms `radix_even_exception` reaches C with `4^(w+1)` and right word `0::V` for the actual pending continuation V. This is a genuine Path, not an oracle assumption or failed inequality. The next task is to characterize V and the post-exception right-stream recovery, where halting is still possible in principle. Full source check pending for H013Descent.
