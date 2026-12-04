# Raw55 OLF1LE/434: exact 84,192,029,983,184,724 halt score

**Theorem (source accepted).** For the one-hole six-state partial machine
`1RB---_1RC0RE_0RD1RA_1LD0RE_0LA0LF_1LE1LB`, every compatible completion either never halts or halts after exactly **84,192,029,983,184,723** successful transitions, i.e. score **84,192,029,983,184,724** counting the halting query. The sole missing slot is A1. The completion with a halting A1 transition attains the latter score; the other 24 completions are everywhere ordinary, hence never halt. The entire cylinder has WeightedBound **84,192,029,983,184,729** (five-step blank-delay allowance).

This supersedes the earlier conjectured infinite-return grammar for the same literal. That grammar did not cover mixed packet tails.

## Exact symbolic acceleration

Use nearest-first zipper notation B(m,W) for state B, left stack `0 1^m W`, empty right stack. Set U=011 and encode W as a list of pairs (n,s), representing successive `U^n 1^s` blocks. The clock derivation uses literal finite protected-tail transition chunks, inductive left/right sweeps and exact return compositions. In particular:

- Pair removal from B(3k+1, U^(2q) L) reaches B(3(k+3q)+1,L) in q(11+8k+12q) transitions.
- Single packet return from B(3k+5,U L) reaches B(4,U^(k+1) 1^5 L) in 28+10k transitions.
- The special mixed-tail cap is an exact 30-transition primitive chunk and enables the return involving W=[(1,5),(2,4)]; the previous conjecture omitted this mixed-tail regime.
- The 101 exact B-return epochs after the first blank move reach B(561889755,W[(2,4)]) after 84,192,029,046,701,790 transitions.
- Final phase takes 936,482,933 transitions and reaches A scanning 1. This is the first undefined slot; no macro uses an undefined entry.

These equalities are proved by induction for arbitrary lengths rather than extrapolated from simulations. The 101-stage replay composes the checked macro theorems using numeric cost equalities, without expanding billion-cell tapes.

## Source and verification

All sources under `im-results/agent9-raw55-re/`:
- [Clock](../im-results/agent9-raw55-re/Raw55OLF1LE434Clock.lean), commit 27995c573a571beea7e0a07ae04c642ad7000713
- [Word](../im-results/agent9-raw55-re/Raw55OLF1LE434Word.lean), commit 696534ead40b97e77f2d9a78a4435a1f816f29cf
- [Replay](../im-results/agent9-raw55-re/Raw55OLF1LE434Replay.lean), commit 1d8b3b198fa892b6724c625ecce9150c0f826e49
- [Original-machine Cover](../im-results/agent9-raw55-re/Raw55OLF1LE434Cover.lean), commit ae50d865111e17804908206991c7ea1fcd170ec5

Original-source Lean 4.36.0-rc2 closure passed [CI 47441814958](https://github.com/FlareZ123/bb6/actions/runs/47441814958); target BB6.Agent9Raw55OLF1LE434.weighted_codes, standard allowed axioms only. The same root proves exact_halts and reached. Codes [7,24,11,17,13,3,14,17,0,20,18,6]. Uses SweepPumping, SparseZipper and OneHoleFirstQuery; the physical-machine bridge is exact.

**Scope:** this eliminates one hard residual of frozen Raw55 E1=0LF/F0=1LE discovery run 47421468835. It does not by itself close the 1LE parent or reduce the global Canonical37 frontier. A common parent bound must be enlarged above the previous 100006 budget.
