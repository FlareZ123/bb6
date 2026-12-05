# Complete shallow barrier handoffs and exact parity transport

This resolves the shallow exceptions left in [OpaqueBarrier.md](OpaqueBarrier.md) up to an explicit recursive handoff on the untouched suffix U. It does not assert that U is safe. Every statement is at the canonical-map interface.

## 1. Exact parameter classification

Let the terminal template at a positive-run barrier have form

    p 3^v (200 3^x) 2 3^y U     (h=1)
    p 3^v 2 3^y U               (h=0)

where y>=1, x,v>=0, with the old terminal template's slack constraints. Ignore an inherited leading run until the first event (leading transport restores it). At d=2, all standard T and LC T2 cases have h=1; R/W1 and LC T3 have h=0. At d=3 the 1LC exceptions with v>0 have h=1.

Every exposed normalized prefix is precisely 3^L tag 3^y U (for tag 123, y=1 and the final 3 is part of the tag, not a second run). The following tables list **every** exposure and the number i of successful odd returns preceding it. Unlisted nonhalting cases return even before reading U.

### 1LA and 0LE, d=2

| template | guard | tag | i | L |
| --- | --- | --- | --- | --- |
| 20201:R | v=0 | 2112 | 3 | 3 |
| 133:W1 | v=0 | 2112 | 5 | 6 |
| 1:T | x=0 | 212 | 2 | 2 |
| 1:T | x=1 | 200 | 5 | 6 |
| 203202:T | x=0 | 212 | 7 | 9 |
| 203202:T | x=1 | 200 | 10 | 13 |

There is no F1 before exposure.

### 0LC, d=2

Only direct-r0-1 with x=0 exposes, to tag 200, i=5, L=6. The original F1 cases (direct-r0-0, direct-r0-2, and direct-r1-s0, all slacks) halt before exposure.

### 1LC, d=2

Direct-r0-1 at x=0 exposes to 212, i=6,L=6; x=1 exposes to 200,i=9,L=10. Direct-r0-0 halts before exposure. All other pre-exposure exceptions are below.

Use (j,l)=(0,0) for direct-r1, (5,6) for direct-r2, (-1,-1) for secondary. For s=0:

| guard | tag | i | L |
| --- | --- | --- | --- |
| v=0,y=1 | 123 | 6+j | 8+l |
| v=1 | 132 | 6+j | 8+l |
| v=2 | 212 | 11+j | 13+l |
| v=3 | 200 | 14+j | 17+l |

For s=1,v=0, direct-r1/r2 expose to 2112 with i=9+j,L=10+l. Secondary-s1,v=0 exposes to 2112 with i=3,L=3. Thus at d=2, some prepared instances formerly classified using physical EOF really have suffix-dependent behavior.

### 1LC, d=3

The only exposures have s=0,v=1. Use (j,l) as above. If x=0, tag212,i=12+j,L=14+l. If x=1, tag200,i=15+j,L=18+l. Other v>0 instances return even. The previously classified v=0 F1 cases are unchanged.

## 2. Why this is an exhaustive, unbounded certificate

[opaque-shallow-certificate.js](opaque-shallow-certificate.js) represents each run by a four-component affine count over a disjoint product of singleton/ray parameter sets. It starts with v=0,1,2,3,>=4; x=0,1,>=2; y=1,>=2, omitting unavailable parameters. Whenever zero/nonzero is not constant on a cell, it splits a natural parameter into zero and its positive ray. Every actual scan consumes a symbol, or consumes an entire variable affine run by a literal self-loop with homogeneous output, valid by induction. Both decoder parity guesses are followed, using the exact scanner and decoder transitions without high-gap clamping. Once the actual scanner is in COPY, exactly one parity path survives; otherwise the cut is exposed, not treated as physical EOF. No expanding the arbitrary U is involved. All cells terminate within the checked 40-return guard, and each verifies the exact outcome and exposure prefix/odd time. The finite partition counts are:

| variant/depth | templates | cells | even | halt | expose |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1LA d2 | 30 | 228 | 216 | 0 | 12 |
| 0LE d2 | 30 | 228 | 216 | 0 | 12 |
| 0LC d2 | 32 | 178 | 154 | 22 | 2 |
| 1LC d2 | 40 | 235 | 198 | 6 | 31 |
| 1LC d3 exceptional subset | 3 | 120 | 108 | 0 | 12 |

These 989 disjoint affine cells are not sample points. The partition is per terminal-template instance; different initial templates can overlap. The previously certified large-depth thresholds cover the rest.

## 3. Exact transport through the exposed prefix

Write S(U)=20 Q (even) or V (odd). Let c(U) be the number of successful primitive moves in that section. For n>=0,y>=1 the following identities hold for arbitrary U and all nine variants where the prefix is applicable. Each row gives S(3^n tag 3^y U) and its cost above c(U). Add 10(n+y) to every successful-return surcharge.

| tag | S(U) even: output, extra constant cost | S(U) odd: output, extra constant cost |
| --- | --- | --- |
| 212 | 20 3^(n+y+2) Q, 24 | 3^(n+y+2) V, 24 |
| 2112 | 3^(n+y+3) Q, 22 | 20 3^(n+y+2) V, 40 |
| 200 | 20 3^n 4 3^y Q, 16 | 3^(n+1) 21 3^(y-1) V, 24 |
| 132 (1LC only) | 20 3^(n+1) 21 3^y Q, 32 | 3^(n+1) 4 3^y V, 24 |

If S(U) halts, the prefix also halts, with additional cost 4(n+y)+12,16,9,11 respectively. All four preserve the child gate multiset, except 132 adds one F0 at gap3. These equations show exactly why the cut cannot simply be treated as EOF: 2112 reverses output parity, 200 reintroduces a wrapper, and 132 is a different wrapper transfer.

For proof, in the common scan, 212 emits four ordinary run-one tokens, 2112 emits five, 200 emits [1,2], and 132 in 1LC emits [1,1,2,1]. Each returns to A,D=1 before the suffix. Leading threes each emit [1,1]. The even decoder starts pending0, odd pending1; pair(1,1)=3 costs6, pair(1,2)=4 costs7, pair(2,1)=21 costs15. Appending 200's two tokens and at least one pair of ones ensures the pending state is restored, even if it temporarily becomes2. The parity switch on 2112 changes the initial decoder surcharge by 12. The scan costs are 12,16,9,11 plus4(n+y). Combining these token and cost equations gives the table, including the no-decoder F1 surcharge.

The only non-A exposure is 1LC tag123, whose cut is in B0. If U is empty or U=g W,g>=3, the next return is even:

    S(3^n 123 g W) = 20 3^(n+1) 222 (g-3) W,
    cost = 10n+59.

At EOF omit the residual (g-3) W. If U=2 W, the next return obeys

    S(W)=V odd: 20 3^(n+1) 22 V, extra 10n+48;
    S(W)=20 Q even: 3^(n+1) 421 Q, extra 10n+30;
    S(W) halts: halt, extra 4n+14.

In all these 123 cases add one F0 at gap2 and one at gap3. This follows by consuming 1232, which emits five tokens [1,1,2,2,1] and returns to A; on g>=3 or EOF the same tokens finish directly with a=1. The U-leading 0/1 continuation is not reduced to the ordinary child map in this theorem, but is precisely the existing B0 scan state. In particular every suffix beginning with one of the six funded tags (starts2 or4) is covered.

## 4. Compositional consequence

The 212 exposure is exactly ordinary leading transport to U for its entire remaining first phase, with an additional first-return clock surcharge4 relative to the shifted child (and the corresponding extra4 on F1). Thus a separately certified even first phase for U resolves this exception with no credit assumption. A 200 exposure is exactly the existing countdown-tag wrapper with effective initial counter y+1, so a finite child trace and y+1 >= peak(U) resolve it by GeneralCreditLift. A 2112 exposure returns even immediately whenever S(U) is odd; for example every U beginning in 4, or 20 followed by a positive 3-run, has this property. A 132 exposure returns even immediately on even S(U); otherwise it reduces to a 4-wrapper of the child output with explicit credit y plus its leading run. A 123 exposure returns even immediately when U starts4, or starts20 (since S(0W) is odd), independently of deeper unknown counters. These exact reductions support recursive composition at arbitrary internal barriers and avoid an artificial fixed cutoff.

This does **not** close the root invariant: 2112 can reverse an even child into an odd continuation, a 200/132 handoff can be underfunded, and a 123 cut can lead to B0 continuations when U begins0/1. Moreover arbitrary authentic inner stacks need not satisfy the ordinary funding inequalities. No literal decision, global upper bound, or original-source Lean acceptance is claimed.

Reproduce the exact partition with node opaque-shallow-certificate.js. The counted transport is implemented in opaque-handoff.js. A seeded independent RLE diagnostic tested 16,001 arbitrary-suffix instances, comparing endpoint, primitive cost and gate multiset (including halts); all passed. Those tests are diagnostics; the token equations and finite affine partition prove the unbounded statements.
