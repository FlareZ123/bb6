# Raw132 E0=1LC: exact D1 sibling proof program

## Two hard one-hole literals closed

The initial D1=0RF discovery run 46602883908 stopped at precisely two unresolved one-hole tables, whose E1 slot is unassigned:

| ID | Literal | Lean result |
|---|---|---|
|2006|1RB0LA1RC1RA0RD0LB0RE0RF1LC---1LF0LA|Raw132LCRunPair.cover2006|
|2009|1RB0LA1RC1RA0RD1RB0RE0RF1LC---1LF0LA|Raw132LCRunPair.cover2009|

Both are now source-accepted in [run 46604054211](https://github.com/FlareZ123/bb6/actions/runs/46604054211), pinned 46529c0cad8c46023bbe5a63f62818040da9586a. The proof uses an exact finite two-stack inductive invariant, not bounded primitive simulation.

At A0 represent the left half, nearest-first, as concatenated blocks 1^k0 and the right half as concatenated blocks 0^z1^o, excluding the current zero. The deterministic generator simulates a finite local window comprising at most one left block and two right blocks. Unknown tails are represented by sentinels. Successful local rules return to A0 without accessing the sentinel, and align output blocks before the untouched tails. The Lean bridge checks every rule with universally quantified tails using definitional equality of primitive transitions and bit-equivalence (identifies trailing blank zeros). Closure explores three-block prefixes with whole-stack edge validity, accounting for every possible exposed suffix after popping one left block and two right blocks. Empty suffixes are explicit. This is an overapproximation of the unbounded orbit, not a finite tape cutoff.

For 2006 the certificate has 366 states, 63 left edges, 276 right edges, and 102 exact primitive contexts. For 2009: 306 states, 48 left edges, 223 right edges, and 87 contexts. Positive macro costs and closure establish arbitrarily long assigned-transition runs, hence every compatible completion never halts. The Covers hold at any weighted bound B, including 0. No E1 assignment is needed.

Source: gen_lc_run_cert.js, Raw132LCRunKernel.lean, Raw132LCRunCert.lean, Raw132LCRunBridge.lean, Raw132LCRunPair.lean. Original-source run artifact 15464174624, compiled artifact 15464019780 (SHA256 24637aed23486c420863d8b0afe2ecb8a6b75766b280f4f6263cd271622e72f8).

## Exact first-hole parent reduction

[Run 46604515205](https://github.com/FlareZ123/bb6/actions/runs/46604515205) accepted Raw132E0Parents.lean, with six distinct exact reductions (E0=1LA,1LB,1LC,0LE,0LF,1RF). LC D1 is queried after 6 transitions. Its fourteen immediate cycle children are closed, leaving 1LA,1LB,1LD,0LE,1LE,1RE,0LF,0RF,1LF,1RF; halting choice is covered by the weighted first-hole theorem. The LC equality for D1=0RF is checked. These are conditional reductions only, not complete E0 Covers.

## Paired-digit invariant for two additional hard literals

[PairCounter.md](PairCounter.md) proves on paper that 2551 (D1=0LE) and 7170 (D1=1LE) are nonhalting for every completion of their exact one-hole literals, by a shared regular language and exact positive-cost return map. The original-source Lean draft is [Raw132LCPairCounter.lean](Raw132LCPairCounter.lean); compiler acceptance is pending. These must be grafted into the exact receiving D1 siblings after source acceptance. No whole-child Cover follows yet.

## Exact ternary-counter invariant for 2485 and 2552

[TernaryCounter.md](TernaryCounter.md) proves both D1=0LE literals nonhalting on paper using the common invariant `(dd|cd|bb)*(epsilon|cc|b|dcc|ccc|bac)` on paired digits. The exact primitive return rules yield exponential clocks 27(3^n-1)+4n and 33(3^n-1)+4n-9. All 7,502 primitive diagnostic comparisons passed; no Lean acceptance or whole-child Cover claimed. Residuals 923 and 1106 are now covered by the separate octal-word and dual-counter proofs below. All these paper proofs still require source acceptance.

## Exact octal-word invariant for 923

[OctalCounter923.md](OctalCounter923.md) gives five arbitrary-tail primitive returns, a regular invariant (each internal restricted octal digit 0/2/6 follows 4/5), and exact blank-root clock 28+15(5^n-1)/2+8n to the A hub with (001)^n right tape. All-time paper proof, with 27,594 primitive comparisons and 13,593 finite Good word closure checks as diagnostics. Only E0 is queried. Lean adapter not yet accepted.

## Synchronized two-sided binary counter for 1106

[DualCounter1106.md](DualCounter1106.md) gives exact authentic entry H(1) at t=52 and unbounded two-sided counter H(n)->J(n)->H(n+1), cost 42+10 trailing ones(n). Left digits 0b and right digits 00b encode the same n; the exact attained clock is 52n+10-10 popcount(n). 8,192 successive diagnostic returns passed. All five D1=0LE hard leaves have mathematical paper proofs now, but source Lean acceptance and packed child join are still required.

## Next assembly

The exact D1=0RF candidate generation artifact 15464149047 is reused without repeating discovery. The hard roster is Raw132E01LCD10RF.hard.tsv. The generic packed emitter verifies that the accepted literal proofs match each outstanding table, rejects any unproved or stale leaf, and generates the entire cut proof at weighted bound 100000. The other nine D1 children were dispatched using the same gate at 08:12Z. A completed six-hole Cover requires success of each actual root theorem, not just scanner success. No decrement of Raw132 or Canonical37 claimed.

## 2026-12-03: remaining mathematical roster closed at paper level

6272 now has an unbounded two-parameter pumping certificate in [DoublePump6272.md](DoublePump6272.md), checked symbolically with affine run-length coefficients by `check_double_pump.cjs`. This joins 923, 1106, 2485, 2552 and the earlier 2551/7170 proofs. No unresolved *paper-level* leaf remains in the five-candidate continuation roster; Lean/source acceptance and packed Cover joins remain distinct tasks.
