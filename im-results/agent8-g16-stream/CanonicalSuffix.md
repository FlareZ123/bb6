# Canonical and adaptive suffix reuse for G16 grouped words

## Exact statement and proof

Let f_s(x)=floor((x+s)/2)+2 when x+s is even and +5 otherwise, with s>=0. A grouped input phase has positive time dt and mass s+6. It emits exactly one signal of mass x+s+6-f_s(x), active iff x+s is even. For x>=3 every outgoing active signal has mass at least 6. The cap [3,M] is invariant for a word whenever M>=max(s)+9.

Within a residue modulo 5, f_s is nondecreasing: f_s(a+5d)=f_s(a)+5e with 0<=2e<=d+1. Therefore after H carries, any same-residue pair separated initially by at most 5*2^H is separated by at most 5. For each of the five starting residues, choose the smallest and largest members of [3,M]. If 2^H>=M, every starting digit's state after H phases equals the state of one of these two representatives (monotonicity and congruence). Its entire subsequent output agrees with that representative, by determinism.

Consequently, a compressed input word u++v with |u|=H may be evaluated for arbitrary x by expanding only u and reusing a representative's exact output suffix on v. This includes state, active/passive type, mass and elapsed time. The theorem is not a finite-prefix approximation.

Lean: [G16CanonicalSuffix.lean](G16CanonicalSuffix.lean), source closure [46543128744](https://github.com/FlareZ123/bb6/actions/runs/46543128744), accepted at a6890d4ead161a6ddb7739f0a25f10d4ccf6bc30. Target canonical_splice, plus exact cap, output length and conservation.

## Adaptive improvement: at most six long-word suffix classes

For arbitrary a,b (not necessarily congruent), |f_s(a)-f_s(b)| <= floor((|a-b|+5)/2). This follows by doubling both branches: their constants differ by 5. After H steps with 2^H>=M, every pair starting in [0,M] differs by at most 5. Thus at most six distinct states can occur after H phases, regardless of the initial range. See [G16LongEnvelope.lean](G16LongEnvelope.lean), accepted [46543802474](https://github.com/FlareZ123/bb6/actions/runs/46543802474), theorem cap_close.

One can retain actual prior evaluations as representatives instead of canonical artificial endpoints. As each query emits its first H phases, look for a state identical to any cached trajectory at the same phase. If found, reuse the remaining output, without any further recursion. If not, create a new representative. Each distinct representative has a distinct state after H phases, so there are at most six full recursive evaluations per long DAG node. The argument does not bound the number of short prefixes produced or the number of distinct input nodes across multiple tower lifts.

The output is represented as an interned word of active and passive leaves. A separate exact normalization accumulates passive mass and elapsed time into the next active leaf, preserving residual tail mass/time. This permits iterative composition without flattening logical words. In a single fixed-cap traversal of a DAG, each of N nodes needs at most six full recursive evaluations; there are at most 12N recursive child queries. Each uncached query emits at most H prefix leaves, plus concatenation/suffix-cut work depending on grammar height. This is a per-traversal complexity result, not a polynomial bound on all future tower grammars.

## Reproduction and limits

- canonical-suffix.cjs and canonical-suffix-receipt.json: 6,000 direct comparisons across 101,424 phases, a synthetic 2^1024 input period producing exactly 2^1023 outgoing carries, represented by 3,078 raw nodes and 4,094 grouped nodes.
- adaptive-suffix.cjs and adaptive-suffix-receipt.json: 6,000 direct comparisons across 175,728 phases, six maximum representatives, 2^1024 synthetic period yielding 1,029 raw and 3,074 grouped nodes with 7,158 direct phase steps.
- On the genuine seed [9,10], both agree with the separate sparse implementation on every checked field through event 16 at the 500,000-node cap. At event 16 the adaptive version stores 238,878 total nodes vs 410,580 for the canonical implementation. Both encounter the cap before event 17. Only seven adaptive suffix merges were observed by event 16. The authentic words are much less compressible than constant synthetic words. These experiments are not an extension of the existing 53-event computation.

The mathematical value is a uniform bounded-suffix transduction theorem and proof-checker design option. A better grammar or a root-specific invariant is still needed. Do not equate synthetic compression with actual all-depth coverage.
