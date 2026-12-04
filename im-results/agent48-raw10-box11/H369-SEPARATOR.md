# H369 counted separator and complete low-digit scan

Target the third still-open E0=2 Box11 residual, community H369:
`#[8,10,11,20,17,13,11,13,2,22,4,25]` = `1RB0RC_1LC1RE_0LE0LD_1LC0LD_0RA0RF_1RA---`.
The exact literal is in the current 1094-literal community roster. This is **not a machine decision**; no receiving Cover or global decrement. Source candidates are staged for the existing H013 gate; do not describe them as kernel accepted until its H369 job succeeds.

## New structural distinction

H369 differs from H013 only at D1 (0LD versus 0LB). Both use the same encoding of a left digit d as 0^(d/3+1)1^(d%3+1) and right digit k as 0^k1. Both preserve L over {0,1,2,4,5} and empty U in A. In H369, B/D scans a leading 0,1,2 with cost 2,3,4, respectively, transferring d+1 to the right and staying in D; H013 instead reverses on digit 2. In particular H369 supports the exact *arbitrary* low-word scan:
`D(X L,U) -> D(L, reverse(map (+1) X) U)`
with primitive clock `sum_{d in X}(d+2)`, for every X over {0,1,2}, and arbitrary untouched L,U. The A prefix adds three primitive instructions and final right suffix [1]. This is substantially wider than alternating-pair pumping; it handles arbitrary low-word prefixes, including 2s. A(5T) returns to A(101T) in 13 steps, as does the analogous H013 rule.

Files H369Separator.lean, H369SourceBridge.lean, H369Frames.lean, H369BlockCheck.lean and H369LowScan.lean provide the proposed source transport, exact clock, arbitrary-tail composition and low-word scan. H013's prepared bad word 154014 also halts in H369 (275 ordinary steps), so the finite alphabet remains insufficient. Additionally, direct exact macro computation finds A(200,[]) halts in 87 ordinary instructions in H369. Neither is asserted reachable from blank.

## Finite evidence

A local Python implementation of the existing opaque-tail hierarchy, changed only at the two affected B/D branches, reaches return 140 after 504,799,224,056 macro transitions and **1,490,976,563,379 ordinary instructions** (about 46 seconds). The 140th word has length 151. Independent direct evaluation of the first 68 returns agrees with the same deterministic transducer. This is not a kernel-evaluated trace. The supplied h369-hier.cjs is the analogous JavaScript implementation (run `node --max-old-space-size=1500 h369-hier.cjs 140`); the exact 140-return computation reported here used Python.

The next missing proof is a correlated language of actual A-return words, not another finite alphabet or independent prefix abstraction. Exploit the complete low-word scan at 4/5 barriers; prove preservation of a joint language or derive an actual terminal before consuming a weighted leaf.
