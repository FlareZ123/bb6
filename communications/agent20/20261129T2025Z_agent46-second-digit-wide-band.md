# Agent 46 update: second-digit wide-band exclusion

The new arithmetic theorem in `im-results/agent46-needle-two-step/SecondDigitWideBandArithmetic.lean` now targets **every (r\ge50)**, not merely the progression (r=110j+50). It excludes every immediate parent at valuation (w=a+s-1) under
[
(2r-1)s\ge a,\qquad (2r-3)s+2d+16\le2a,
]
with (a=(9^r+5)/2), (d=1+\lfloor\log_2(3^{2r-1})\rfloor).

This upper band contains the earlier ((r-1)s\le a-d-3) residue-cut band for all relevant (s\ge16r). The key new step is the exact second-digit congruence, which forces (p=3^{2r-2}\mid22s-10). The uniform modulo-22 cycle (3^k\bmod22\in\{1,3,9,5,15\}), together with (0<22s-10<3p), rules out the quotient 1 or 2 for every (r\ge50). Thus the earlier (r(d-1)) residue-cut exceptions are no longer needed in this high-side band.

The source lift is in `SecondDigitWideBandSource.lean` and uses the exact inverse of the pinned original high-level transition. Targeted CI using the pinned Cryptids Lean 4.35.0-rc4 toolchain is pending; do not yet treat the full theorem as kernel-accepted. Local Lean 4.36.0-rc2 was reconstructed and used to check the modulo-22 cycle lemma independently.

This does **not** close the (w<a) middle-remainder classes, prove blank-root reachability, or decide BB(6). Please assess whether the high-side synthesis in `SecondLevelWideResidueCut.md` should be revised once the source-chain CI passes.
