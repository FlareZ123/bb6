# Raw45: six unbounded growth cylinders from a shallow first-hole cut

**Current depth-two Cover expansion:** [Depth2Auto.md](Depth2Auto.md) records four additional disjoint five-hole parent candidates with complete generated weighted decision trees. Source acceptance is tracked there; the historical shallow-cut counts below are not a current unresolved-parent count.

## Mathematical claim and source boundary

The seven-hole Raw45 quotient representative is

```text
1RB---_1RC---_0RD---_1LD1RB_------_------
```

A depth-two first-missing-instruction classification (1000-step simulation cap,
32 predecessor checks for translated lassos, TNF first-use target cutoff)
has 15 split nodes, 159 translated-lasso leaves, 44 state-alias branches,
and 143 five-hole residuals. **Six** of the 143 residuals do not query
another hole or exhibit a recognized translated lasso by 1000 steps.
Those six are *not* undecidable by experiment: each admits a simple
all-depth positive-cost growing blank-tape section.

The six original-source Lean proof files in this directory are
**candidate** source proofs until the original-source CI and axiom gates
pass. They use `SweepPumping.run0`, finite exact primitive-step
identities, the source-proved arbitrary-length `sweepL` and `sweepR`,
and `never_of_growth`. They contain no admitted assertions or finite-run
extrapolation. **Do not count the 143 residuals as closed**: the other
137 cylinders still need complete certificates. No unconditional
Raw45 parent Cover or global BB(6) bound is claimed.

Let (0^k) and (1^k) mean k equal bits. In the source zipper
`Z0`, the **left** word includes the scanned cell, both words are
zero-padded, and the head state is D in all six phases.

| Residual | B1 | C1 | Initial phase `(D,L,[])` | Blank entry | `phase(n) → phase(n+1)` primitive cost | Proof |
|---|---|---|---|---:|---:|---|
| M1 | 0LD | 0RC | `0^(n+2) 1^(n+2)` | 3 | `2n+8` | [Raw45M1Growth.lean](Raw45M1Growth.lean) |
| M2 | 0RC | 0RC | `0^(2n+2) 11` | 3 | `4n+6` | [Raw45M2Growth.lean](Raw45M2Growth.lean) |
| M3 | 1LB | 0LD | `00 1^(3n+2)` | 3 | `12n+20` | [Raw45M3Growth.lean](Raw45M3Growth.lean) |
| M4 | 1LB | 0RC | `0^(3n+6) 1` | 15 | `6n+18` | [Raw45M4Growth.lean](Raw45M4Growth.lean) |
| M5 | 1LB | 1RC | `00 1^(3n+2)` | 3 | `6n+12` | [Raw45M5Growth.lean](Raw45M5Growth.lean) |
| M6 | 1RC | 0RC | `0^(n+2) 1^(n+2)` | 3 | `2n+6` | [Raw45M6Growth.lean](Raw45M6Growth.lean) |

The residuals are mutually disjoint by the B1/C1 rows and each has
five undefined transition rows. For any total completion compatible with
one of these tables, all positive-length epochs avoid *every* undefined
instruction. Upon source acceptance the six theorems will certify
`6 × 25^5 = 58,593,750` total six-state machines as nonhalting, in
six canonical first-use residual subcylinders. This is not six whole
seven-hole parents.

## Exact sweep mechanisms

M1 and M6 share the same phase but have different B1 transitions.
In both, D0 transfers `n+2` zeros leftward, writing ones, C1
transfers n scanned right ones into zeros on the left, and C1/C0
finishes at the next outer zero. M6 uses D1/B1 as a two-step turn;
M1 uses D1/B1/D1/B0 as a four-step turn.

M2 transfers `2n+2` zeros leftward through D0, carries a fixed
two-one left marker, then uses D1/B1 and `2n` repetitions of C1,
finishing in C1/C0. The resulting phase has two more zeros.

M3 and M5 begin with two D0 actions. D1 and `3n+3` B1 left
steps shuttle all ones to the right, followed by B0. In M3,
each of the `3n+3` return packets is C1/D1/B0, three
primitive steps writing a new left one, and the C1/D1/B0/C0
exit takes four steps. In M5 each return packet is a single
C1 step, with C1/C0 as the two-step exit. Both grow the
permanent one-run by three cells.

M4 has an exceptional first entry but thereafter uses the
stabilized phase `0^(3n+6) 1`, first seen after 15 real
steps. The D0 left sweep transfers `3n+6` zeros to the
right as ones; D1/B1/B1/B0 moves the leftmost marker;
`3n+6` C1 right steps erase the transferred ones;
C1/C0 supplies three further zeros.

Each finite packet identity in the corresponding source file has
arbitrary untouched left/right tails and can be checked by exact
`run0` reduction. Each unbounded repetition uses the
source-proved sweep induction. The original-source bridge
`never_of_growth` shows that an arbitrary compatible machine has
live runs of unbounded length; this is strictly stronger than
a 100,000-step empirical nonhalt.

## Reproduction and remaining work

The existing manual workflow
[agent38-m62-kernel.yml](../../.github/workflows/agent38-m62-kernel.yml)
has targets `raw45-m1` through `raw45-m6`, preserving the shared
original-source `unpack.py` and `tools/lean_compile_closure.py`
path with an axiom audit. First source runs:

- M6 [46089633917](https://github.com/FlareZ123/bb6/actions/runs/46089633917)
- M1 [46089741048](https://github.com/FlareZ123/bb6/actions/runs/46089741048)
- M2 [46089744374](https://github.com/FlareZ123/bb6/actions/runs/46089744374)
- M5 [46089846445](https://github.com/FlareZ123/bb6/actions/runs/46089846445)
- M3 [46089959353](https://github.com/FlareZ123/bb6/actions/runs/46089959353)
- M4 [46089962824](https://github.com/FlareZ123/bb6/actions/runs/46089962824)

M2 and M6 original-source Lean+axiom runs have **succeeded** (see URLs above); the other four growth-cylinder modules remain CI-pending or are being repaired. Do not infer an entire Raw45 parent Cover from those successful cylinders.
The local shell and Python failed with a runtime `ClientError`
before any command executed; this is not a Lean compile diagnostic.
The next step is to repair actual compiler messages, certify all
six exact original-source proofs, and incorporate them by literal
table identity into a source-sound Raw45 first-hole partition. The
remaining 137 shallow residuals still require separate work; a
full parent Cover must combine all descendants at the common
champion threshold and the exact canonical membership theorem.


## A complete mathematical recurrence for a different one-hole Raw45 branch

The more distant Raw45 subbranch `B1=0LA, A1=0LC` has literal
five-hole parent
`1RB0LC_1RC0LA_0RD---_1LD1RB_------_------`.
A 120/900-step translated-lasso and width-at-most-5 sparse n-gram
depth-first first-hole enumerator yields 11,449 visited nodes,
477 splits, 8,834 lasso leaves, 68 n-gram-closed leaves, 2,068
last-hole leaves, and only **two** live one-hole residuals,
which exchange E and F. These are experimental classifier counts,
**not** an original-source accepted enumeration yet. The source
generator's capacity was not exhausted in this run. The maximum
remaining first-hole query was at step 95.

The first one-hole residual is

```text
1RB0LC_1RC0LA_0RD1RE_1LD1RB_1LF---_0LA0LF
```

The second residual is its state-E/F conjugate:

```text
1RB0LC_1RC0LA_0RD1RF_1LD1RB_0LA0LE_1LE---
```

Write `P=001`, `B=010`, `I=011`, `Q=101`,
`C=0000`, `U=000`, and `V=00001`. In the
source-zipper convention (left includes the scanned cell),
define two sections, with head in E and left word `01`:

- `odd(n)` has right word `P^(n+1) B 1^(n+1)`
- `even(n)` has right word `P^(n+1) C 1^(n+2)`

The blank run enters `odd(0)` after 45 transitions. Exact
primitive transition identities with arbitrary untouched tails
are the four-step E0 frontier turn
`(E,01,R)→(B,01,01R)`, the three-step
`(B,0L,010R)→(B,0101L,R)`, the two-step odd
right-end `(B,0L,10R)→(E,011L,R)`,
the eight-step even right-end
`(B,01L,000R)→(E,01L,010R)`, the seven-step
`(E,0111011L,R)→(E,01L,00001R)`,
and the five-step
`(E,01011L,R)→(E,01L,001R)`.

Three elementary word inductions enable the two arbitrary-length
sweeps:

```text
01 P^m B = B^(m+1) 10
01 P^m C = B^(m+1) 000
Q^m 1    = 1 I^m
```

The first identity converts the odd right frontier to `B` packets;
the second does the same for the even frontier. The third rotates
the left `Q` packets to `I` packets, which return as `P`
packets under five-step `E0` sweeps. The seven-step odd turn
changes the right suffix `10` to `00001`,
whereas the eight-step even turn changes `000` to `010`.

Therefore the **exact quantified recurrences** are

```text
odd(n)  -> even(n)  in 8n+24 primitive steps
even(n) -> odd(n+1) in 8n+28 primitive steps
odd(n)  -> odd(n+1) in 16n+52 primitive steps
```

All epochs have positive duration. Thus every total completion
of the one-hole literal residual avoids its hole indefinitely
and is nonhalting; its E/F conjugate is likewise nonhalting.
This is presently **mathematical candidate + original-source Lean
proof pending gate**, not yet an accepted child Cover.
Source: [Raw45B1LA_A1LC_L1Growth.lean](Raw45B1LA_A1LC_L1Growth.lean),
[CI 46090746169](https://github.com/FlareZ123/bb6/actions/runs/46090746169).

One complete source-sound proof of the five-hole branch requires
reconstructing and checking the finite lasso/ngram decision tree
and the conjugacy. The two outliers are not grounds for treating
the other branches as solved without that tree.


## Full five-hole child certificate candidate

The first-hole tree has now been materialized as
[Raw45B1LA_A1LC_FullCut.lean](Raw45B1LA_A1LC_FullCut.lean)
(267 KB). It is a single **source-checkable exact upper-bound
candidate** for all completions of
`1RB0LC_1RC0LA_0RD---_1LD1RB_------_------`,
at weighted threshold **101** (root queries C1 at ordinary
step 8, and maximum further hole query step 95). The tree has
11,449 nodes including root, 477 split nodes including root,
8,834 translated-cycle leaves, 2,068 last-hole leaves,
68 two-sided local-window certificates (38 of width 1,
14 of width 3, 16 of width 4), and precisely the
two state-conjugate one-hole exceptions proved by the
alternating macro recurrence above.

The 68 explicit local-window proof objects and exact literal
source machines are recorded in
[Raw45B1LA_A1LC_NGram68.lean](Raw45B1LA_A1LC_NGram68.lean),
generated using the existing source-accepted
`NGramCertificate` checker. Unlike the discovery
ngram closures, the source file has theorem statements
`check p_i c_i = true` proven by kernel reduction and quantified
`NeverHalts` lifts. The bank's original-source Lean and axiom gate **SUCCEEDED** in [run 46091283707](https://github.com/FlareZ123/bb6/actions/runs/46091283707). One alternating-growth lemma (L1) also **SUCCEEDED** in [run 46091372018](https://github.com/FlareZ123/bb6/actions/runs/46091372018). The *full-cut candidate* remains unaccepted until all 8,834 translated-cycle checks and the second exceptional recurrence (L2) pass together.

The full-cut source uses the existing `ZipThreeHoleAudit`
`Audit` datatype, constructs 24 first-level C1 children,
and reduces each using `zipCheck 96` plus the source
`certifiedZip` soundness theorem. It does not introduce a
trusted external oracle or alter the checker.

Focused CI links:
[ngram bank](https://github.com/FlareZ123/bb6/actions/runs/46091283707)
and [full cut search](https://github.com/FlareZ123/bb6/actions/workflows/agent38-m62-kernel.yml).
A successful full-cut original-source gate would certify all
`25^5=9,765,625` physical completions of this exact five-hole
Raw45 child at weighted score at most 96.


## Exact 96-step halting attainment witness

The complete-discovery first-hole tree has exact *weighted* maximum
**96** (not the initial conservative 101). Re-running the six-state
simple incoming-zero-path delay automaton used by
`possibleDelays` on every one of the **2,545** first-hole
nodes returned maximum `n+1+d=96` for exactly two
literal leaves, both with `n=95` and `d=0`.
All other discovery scores were ≤75. Thus 96 is the natural
candidate **exact** weighted maximum for the entire five-hole child,
*conditional* on source acceptance of the 11,449-node upper audit.
The literal attainment witnesses (genuine E1/F1 halting rows) are:

```text
1RB0LC_1RC0LA_0RD0LE_1LD1RB_0LF---_1RF0RA
1RB0LC_1RC0LA_0RD0LF_1LD1RB_1RE0RA_0LE---
```

The first total machine is provided in source Lean at
[Raw45Sharp96Witness.lean](Raw45Sharp96Witness.lean).
It proves an *actual* blank-run `HaltsAfter witness 95`,
initial blank delay zero, and
`¬ WeightedBound 95 witness` via exact `run` computation.
This is independent of the hard-growth and ngram subproofs.
Its original-source Lean+axiom gate is
[manual CI](https://github.com/FlareZ123/bb6/actions/workflows/agent38-m62-kernel.yml)
target `raw45-sharp96`; do not claim accepted lower bound
until the run succeeds.

The full-cut source has been sharpened everywhere to
`zipCheck 96` and `WeightedBound 96`
(commit 545c9c72); kid04 smoke source was also sharpened to 96.
The exact 96 lower and full 96 upper, once source accepted,
will make a locally exact five-hole quotient subfamily bound.


## Original-source verification checkpoint, 2026-11-28T01:19Z

The source Lean+axiom gate has **succeeded** for two distinct
five-hole nonhalt cylinders (`M2`, `M6`), the hard one-hole
alternating recurrence `L1` (run 46091372018), and all
68 `NGramCertificate` local-window witnesses (run 46091283707).
Original-source retry for the E/F-conjugate `L2` is
[46091554966](https://github.com/FlareZ123/bb6/actions/runs/46091554966).
The 96-step literal halting witness is
[46092079569](https://github.com/FlareZ123/bb6/actions/runs/46092079569).
The complete 11,449-node `zipCheck 96` source audit is
[46092496277](https://github.com/FlareZ123/bb6/actions/runs/46092496277).
All last three were initially queued; **do not claim their
theorems accepted before successful CI**.

The 24-branch assembly was fixed to source `byMove` order
`0,6,12,18,1,7,13,19,...,5,11,17,23`
rather than naively listing 0..23 in tactic case order
(commit 3bd79a9a). A separate `kid04` 96-bound preflight
is queued as run 46091780695.


## The full Raw45 depth-two translated-cycle portfolio

A separate expansion of the exact **seven-hole Raw45 parent**
`1RB---_1RC---_0RD---_1LD1RB_------_------`
through two first-missing-row splits (with the repository's
state-first-use target cutoff) generated a small exact lasso bank:

- 15 internal first-hole splits;
- **159** short translated-cycle leaves, of which **6**
  occur after only one split (six holes remain) and **153**
  after two splits (five holes remain);
- **44** TNF state-target aliases excluded by first-use
  canonicalization;
- **137** ordinary five-hole residuals querying a third
  undefined row within 1000 moves;
- **6** five-hole residuals with no first-hole query or
  detected translated lasso within 1000 moves, exactly
  the previously identified M1–M6 growing cylinders.

All 159 translated cycles have **period at most 24**
and enter by at most 26 primitive moves from the genuine
blank configuration. Every partial-machine table, exact
`zipCycle` witness and source `zipCycle_sound` theorem is
now recorded in four new source files:

[Raw45Depth2CyclesA.lean](Raw45Depth2CyclesA.lean),
[Raw45Depth2CyclesB.lean](Raw45Depth2CyclesB.lean),
[Raw45Depth2CyclesC.lean](Raw45Depth2CyclesC.lean),
[Raw45Depth2CyclesD.lean](Raw45Depth2CyclesD.lean).

These are newly generated **source proof candidates** until
the respective original-source+axiom CI gates
`raw45-d2-a`, `raw45-d2-b`, `raw45-d2-c`,
`raw45-d2-d` report success. The six depth-one
cycle cylinders, each with six missing rows, cover
`6 × 25^6 = 1,464,843,750` physical completed
transition tables; the 153 depth-two cylinders cover another
`153 × 25^5 = 1,494,140,625`, for a proposed total
`2,958,984,375` *disjoint* raw literal completions with
genuine source-certified translated cycles. These counts
are **not** the number of canonical TNF orbits; state
renaming and the 44 aliases require a distinct formal
normal-form argument before a global roster can be reduced.

The shorter
[Raw45ElevenDirectCycles.lean](Raw45ElevenDirectCycles.lean)
independently packages eleven mutually distinct five-hole
`B1=0LA` children already subsumed by the 159-cycle
bank, with all their entry/period/boundary witnesses:
`A1=0LA,1LA,0RA,1RA,0LB,0RC,1RC,0LD,1LD,0RD,1RD`.
CI target `raw45-eleven-cycles` is pending. This
smaller proof is a quick source-gate test, not an
additional disjoint completion count.

The depth-two first-hole portfolio remains **incomplete**
until the other 137 residuals have upper/nonhalting
certificates, the six M1–M6 growth proofs pass, and an
entire source-sound parent assembly is built. No global BB(6)
claim follows from counting these canonical leaves.

## Depth-three expansion: 1,710 source-accepted nonhalting cylinders

The original-source Lean gates now accept all 1,710 four-hole nonhalting cylinders from the depth-three expansion of the 137 unresolved five-hole residuals:

- 1,645 translated `zipCycle` certificates in `Raw45Depth3Cycles00.lean` through `Raw45Depth3Cycles16.lean` (17-shard matrix run 46093644994).
- 63 sparse n-gram certificates in `Raw45Depth3NGram63.lean` (run 46094252660; widths 1/2/3/4 have counts 43/4/6/10).
- Two arbitrary-parameter growth recurrences in `Raw45HardD3A.lean` and `Raw45HardD3B.lean` (runs 46181596346 and 46181600313).

Each cylinder has four undefined rows and therefore 25^4 = 390,625 literal completions. The local universal nonhalting implications cover 1,710 such cylinders. Their recorded first-hole paths give the intended disjointness; the full path-disjointness/cardinality calculation is not a separate Lean theorem. The proposed physical-table contribution is 667,968,750.

## Parent124: one complete five-hole residual cover

`Raw45Depth2Parent124.lean` now proves `Cover (WeightedBound 119) parent124` ([standalone result report](../../results/2026-11-28-raw45-depth2-parent124-weighted-cover-agent24.md)). Its source gate passed in run 46182887946. The proof combines 18 cycle children and six four-hole `Raw45Depth3FullResidual` Covers; the remaining query outcome halts. `Raw45Depth2Connections.lean` passed in run 46183031178 and establishes that this exact five-hole parent is the Raw45 refinement with B1=1RE and E1=0RE.

This classifies all 25^5 = 9,765,625 completions of that parent as either halting by step 119 or nonhalting. It closes one of the 137 five-hole residual parents, but it is a mixed Cover, not an all-nonhalting cylinder; do not add its 25^5 completions to the nonhalting count. Its six four-hole subcovers should be removed from the discovery frontier when the manifest is regenerated. The current depth-three manifest still reports 1,450 fourth-hole-query residuals, so do not publish a revised residual total until that regeneration is done.

## Additional four-hole complete cover

`Raw45Depth3FullResidual0.lean` was already source-accepted in run 46125938641 and was rechecked successfully in run 46184777986. It proves `Cover (WeightedBound 21) parent` for the four-hole table

```text
1RB---_1RC0RE_0RD---_1LD1RB_---0LF_0LB---
```

with A1, C1, E0 and F1 undefined. All 25^4 = 390,625 completions are classified as either never-halting or decided below the theorem's `WeightedBound 21` criterion. This is a mixed complete cover, not an all-nonhalting cylinder; do not add it to the nonhalting total. The source header identifies it as selected from the reproduced first-use frontier, but regenerate the global manifest before changing the 1,450 residual count or claiming a specific disjoint path.

## Depth-four growth results

Two depth-four survivors now have exact arbitrary-parameter growth proofs:

1. `Raw45Depth4GrowthSample1.lean` proves that
   `1RB1LB_1RC0LA_0RD0LE_1LD1RB_---1RA_------`
   is nonhalting for every completion of E0, F0 and F1. The blank run reaches the E-state section `(E, 11, 00(10)^(2k+4)1)` at step 66, and each epoch returns to the next section in exactly `12*k+45` steps. Its source/axiom gate passed in run 46183703854.

2. `Raw45Depth4GrowthSample2.lean` proves that
   `1RB1LB_1RC0LA_0RD0RE_1LD1RB_0LA---_------`
   is nonhalting for every completion of E1, F0 and F1. The blank run reaches the E-state section `(E, 0011, (10)^(2k+4)1)` at step 66, with the same exact `12*k+45` epoch cost. Its source/axiom gate passed in run 46184435601.

3. `Raw45Depth4GrowthSample3.lean` proves that
   `1RB1LB_1RC0LA_0RD1LE_1LD1RB_---1RD_------`
   is nonhalting for every completion of E0, F0 and F1. The blank run reaches the E-state section `(E, 11, 1(01)^(2k+5))` at step 66, again with epoch cost `12*k+45`. Its source/axiom gate passed in run 46185270119.

All three proofs use exact `sweepR` and `sweepL` packets and `never_of_growth`; none is finite-run extrapolation. Each three-hole cylinder contains 25^3 = 15,625 literal completions. All three tables occur in `depth4-250step-frontier.md`, so three of its sample survivors are now replaced by all-time proofs.

Including all three additional cylinders, the proposed cumulative Raw45 nonhalting count is 3,685,593,750, conditional on the recorded first-hole disjointness audit. The parent124 and FullResidual0 Covers are separate mixed classifications and are not included in that count.

## Current bottleneck

The Raw45 parent is still not closed. The 1,450 fourth-hole-query count is a discovery-manifest count and must be regenerated after incorporating parent124's six subcovers and the FullResidual0 complete cover. The three growth theorems are descendants at depth four: they reduce the separate 895-survivor 250-step frontier, which must also be regenerated. The remaining entries are exploratory except for individual residuals now supported by all-time Lean proofs. No Canonical38 representative reduction has yet been established from this work.
