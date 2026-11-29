# Raw30 / C1=1LB / B1=0RD: complete source-accepted Cover

**Source accepted:** [full run 46270069506](https://github.com/FlareZ123/bb6/actions/runs/46270069506) succeeded at source `7f7d41d2515825352e90d3b507d077a3fcbe1241`. The existing workflow requires the exact `BB6.Agent32Raw30OneLBZeroRD.cover` theorem with the standard axiom profile. Complete artifact **15314359394**, SHA-256 `5f260438f50981acd7b175598eb9627e0f0d6c4fa87223f11b29be258733f236`. Thus this six-hole cylinder has a weighted-2000 Cover over all 25^6 = 244,140,625 literal completions. The five focused hard-leaf checks separately succeeded in run 46270064863, artifact 15314351647, SHA-256 `390148c222a9e2cb0861d05f17cb4e48fd7ea00235ec9ee07c856297a3e73993`. The full 1LB and Raw30 parents remain open.

Independent of the ongoing 0LB child assembly, this six-hole cylinder is
`1RB---1RC0RD0RD1LB1LB---------------`.  The first six transitions
are fixed and each remaining slot has 25 choices.

## Exact cut and candidate certificate census

Exact blank-start canonical first-hole enumeration (500-step horizon,
state-subset and translated side-cycle detection, sparse asymmetric
n-gram closure with widths at most 8 and cap 10000, late simulation cap
100000) produced:

| Category | Count |
|---|---:|
| Total nodes | 71,157 |
| Split nodes | 2,965 |
| Side-cycle leaves | 57,477 |
| Closed state-subset leaves | 1,260 |
| Last-hole leaves | 9,010 |
| Narrow n-gram leaves | 440 |
| Hard leaves | 5 |

Maximum query time among terminal last-hole leaves: 167. All five hard
leaves have exactly one unspecified transition. Four are related growth
machines, and the fifth has a 9-by-6 n-gram certificate (255 states).
The census was initially untrusted discovery; the successful full source run now checks the exact cut and all leaf proof obligations.

## Four simultaneous growth proofs

The exact partial tables are
`1RB---1RC0RD0RD1LB1LB0RE1LE0LF{F0}0LA` where
F0 is one of `0RB`, `0RC`, `0RD`, `1RD`.
A1 is the only hole and no actual transition queries it.

Use head-inclusive nearest-first left words L and nearest-first right
words R, with implicit zeroes beyond the listed words. At section n,
state A scans blank, the left word is empty, and the right word is
`00 1^(2n+3)`. The blank start reaches section 0 in 13 moves.

All four share a five-step preparation
`A([],0011R) -> F(0011,0R)`. The pair variants have the following exact
arbitrary-tail macro equations:
`F(0L,0111R) -> F(000L,01R)` in 6 moves (0RB) or 4 moves (0RC),
and the terminal equation
`F(0L,01) -> E(0000L,[])` in 5 or 3 moves respectively.
Repeat the first macro n times then the terminal one.

The single variants have
`F(0L,01R) -> F(00L,0R)` in 7 moves (0RD) or 5 moves (1RD),
and `F(0L,0) -> E(000L,[])` in 6 or 4 moves respectively.
Repeat the first macro 2n+1 times then the terminal one.

In all four cases the resulting configuration is
`E(0^(2n+5)11,[])`. Each E0 move transfers one zero from the left to
a one on the right. After 2n+5 such moves, E1 and F1 give
`A([],00 1^(2n+5))`. This is section n+1. Thus the exact return costs
are respectively `8n+17`, `6n+15`, `16n+25`, `12n+21` raw moves.
Since every cost is positive and the macro traces never use A1, every
compatible completion is nonhalting. This argument is inductive, not
an extrapolation from a bounded run.

[Raw30OneLBQuadGrowth.lean](Raw30OneLBQuadGrowth.lean) expresses this
common proof using the source-level SweepPumping bridge. The exact
macro equations were independently exercised in head-inclusive list
semantics. The first focused run [46267552502](https://github.com/FlareZ123/bb6/actions/runs/46267552502) failed only in two induction base cases: opaque O/Z wrappers were not simplified. Both base cases now use explicit `simp [O,Z,rep]` (commit 17abc48eb70482ef66f8f24cdf166f71c4228219). Corrected focused run [46270064863](https://github.com/FlareZ123/bb6/actions/runs/46270064863) and full run [46270069506](https://github.com/FlareZ123/bb6/actions/runs/46270069506) both succeeded. The first run did not reach the fifth certificate.

## Fifth hard leaf

`1RB1LF1RC0RD0RD1LB1LB1RE1LA0RC0LE---` has F1 unassigned. The
least-fixed-point sparse n-gram certificate with left width 9 and
right width 6 has 255 configuration states and 49/13 left/right edge
keys. [Raw30OneLBWide.lean](Raw30OneLBWide.lean) contains the full
certificate and the source-level check; accepted by the corrected focused run.

## Impact

The complete exact Cover discharges the literal mass 25^6 =
244,140,625 of Raw30 (0.16% of its 25^8 cylinder). This is a local six-hole Cover; no global roster removal or complete 1LB parent Cover is asserted.

## Independent exact symbolic macro validation

Run `node check_unary_macros.js` from this dossier. The checker applies the literal transition rules to finite nearest-first words with opaque L/R suffix markers; it aborts on any read or removal of an unknown tail. All 44 exact finite macro equations, including authentic blank entries for all seven growth tables, passed in the JavaScript runtime. Because the unknown suffix is never read, the accepted equations hold for every substitution of finite Boolean words. Together with the displayed arithmetic induction this is an independent nonhalting argument. It does not substitute for the repository's Lean source gate or whole-child Cover. Checker commit d43c0d91a104f060020bb48a67ecf8781e0cee23.
