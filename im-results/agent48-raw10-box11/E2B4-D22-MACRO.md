# E2/B4 D22: nonhalting by exact run-stack graph

Cylinder `[8,16,11,4,17,13,11,22,2,20,12,25]` has unknown F1 only.
The original-source Lean gate [47186239387](https://github.com/FlareZ123/bb6/actions/runs/47186239387)
accepted `BB6.Agent48D22.never` for every compatible completion.
Source commit 4c59dfc208a648aa32cda1e10fb33497aca8e896; artifact
15765660932, SHA256 94755464fda59134a6de523975c4446a84dca5581fe7fd5a47a874c363141f92.

At step 30 the exact ordinary zipper is A, L=101110, R=0101.
Left stack symbol 10o+g decodes to 1^o 0^g, right symbol s≥1 decodes
to 1^(s−1)01. Zero is a sentinel for empty, never a tape symbol.

Rather than extend a finite trace, construct a finite graph language
of arbitrarily long stacks. Each node represents an overlapping
run-symbol window (six on L, eight on R), each edge consumes one
symbol. A head pair selects a certified positive-cost local rewrite.
The 59 distinct rules are literal arbitrary-untouched-tail zipper
computations, with explicit empty-tail conditions when needed.
The invariant includes 14,346 head pairs, 2,044 left nodes and 100 right
nodes. The graph generator's fixed point used 27,828 worklist visits.

The independent Lean checker verifies every possible pop path and a
valid reverse-edge push path, and checks that every resulting head
pair is present. It proves preservation by induction on the accepted
stack words, then existence of arbitrarily long ordinary live prefixes
using SweepPumping and SparseZipper. No native evaluator, sampled
time bound, or search oracle is assumed. The kernel checks 64 shards
of finite closure, plus the 59 exact local identities and seed.

Reproduce with `node e2b4-d22-macro.cjs WORKDIR` and the focused
`e2b4d22macro` gate. The generator is discovery only; its output is
verified by `E2B4D22MacroCore.lean`.
The source-weighted receiving root [47187037428](https://github.com/FlareZ123/bb6/actions/runs/47187037428), artifact 15766815207, SHA256 835e5eb364d44126358d9cf941c9310ed63146f075c9b058ae9158c8dedcdaac, is accepted at unchanged cap 580812725. Four one-hole rows (100 literal tables) remain; no global decrement.
