# Alternating-gap family: exact one-stack dynamics for nine unresolved tables

**Status: all nine have complete counted canonical return maps and a complete first-phase halt/even classification for every recursively-inner-funded mixed stack of depth k>=2 at arbitrary outer counter (six independent clean/dirty tags).** Seven non-LC variants always reach a first even; the two LC variants have exact collision-relative exceptional conditions in [MixedDirtyClock.md](MixedDirtyClock.md), specializing to the five clean cylinder families in [FundedFirstPhase.md](FundedFirstPhase.md). The proof combines signed collisions with exhaustive regular-language terminal computations, covering arbitrary counter sizes and stack depth. Every depth-one and depth-two clean word (including simultaneous underfunding) is also classified, and every depth-three clean word is now classified for arbitrary counters, including three correlated infinite prepared halt families; all 4,780 singleton depth-three halt cells are excluded from authentic ancestry by a global monotone-span theorem, and no authentic depth-two clean even boundary can halt in its first phase; and all 123 bounded autonomous three-counter halt cells are now excluded from every authentic even boundary for every variant. An exact unary range intersection now excludes 3,737 of the 21,290 bounded-outer nonsingleton cells across all nine variants, giving at least 8,517 distinct excluded bounded-outer halt cells together with the singleton fence. The peak-credit extension in [GeneralCreditLift.md](GeneralCreditLift.md) now permits an internal underfunded collision in any of the six phases with arbitrarily many enclosing actual-peak-funded wrappers. The domain is not itself invariant: the unbounded lifted halt cylinder, dirty and simultaneous underfunded endpoints, and the full authentic blank-root orbit remain unresolved. The six standard maps, direct span proof, counted orbit, exact raw halting equivalences, exact streaming transduction, and indexed regular safety/ancestry checker are now [source Lean accepted](GapLean.md). The three extended maps now have a [repository-source-accepted exact counted raw-source adapter and weighted span cutoff theorem](https://github.com/FlareZ123/bb6/actions/runs/47584689695). No Canonical37 decrement is claimed.

The literal tables share `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_`. Their F0 suffixes are 1RA, 0LC, 0RB, 1LA, 0RE, 1LC, 0LE, 1LB, 0RA; F1 is undefined. They are H043, H082, H089, H182, H188, H197, H281, H461, H495 in the November 29 roster. All share authentic C([2,0,2]) after 32 successful primitive moves. C(G) is A1 with nearest-first left gap list G and right word 1101.

## Exact results and executable replay

- [Extended exact counted source interface](GapExtendedLean.md): three LC/defect variants, arbitrary-tail raw proofs, exact halting equivalence, source-level span growth and conservative quadratic clock, weighted DecidedBelow reduction. Full repository import closure accepted in [run 47584689695](https://github.com/FlareZ123/bb6/actions/runs/47584689695).

- [Extended quadratic primitive clock](GapClockExtended.md): counted streaming graph proofs for 1LC/0LC/0LE, exact all-word return/halt clock bounds and weighted final-span reductions. All nine covered at paper level; no new source acceptance or literal verdict. [Checker](clock-extended.js), [receipt](clock-extended-certificate.json).

- [Shared-pair inductive language synthesis](SharedPairSMT.md): source-generated exact SMT-LIB product and independent DFA checker for 0RE/1LB; no invariant found yet.

- [Exact regular marker birth relation](MarkerBirth.md): three fixed source-prefix languages characterize every fresh internal 203V; the fully new 203 seam must consume gap4 in authentic words (prepared 1LC additionally permits 8). Exact low-tag birth preimage for arbitrary suffixes and all-nine variants; no root verdict.

- [All-nine last-write barrier](SeparatedFactorAll.md): after any noninitial 20g with g>=2 (g>=0 for six standard variants), the entire suffix is copied unchanged. Extends separated-tag ancestry to all nine, including one intervening 3; no root verdict.

- [Separated dirty factor ancestry](SeparatedFactorAncestry.md): seven variants, arbitrary deficit, every newly generated noninitial separated double tag with >=2 intervening threes inherits its second low tag literally from the untouched input suffix.

- [Complete B0 and unbounded one-run transport](TokenHandoff.md): all 1LC suffix cuts and all-nine unbounded common seams, exact token-decoder parity and primitive costs; [implementation](token-handoff.js), [17,200 diagnostics](test-token-handoff.js).

- [Lifted dirty halt ancestry](LiftedHaltAncestry.md): all nine, arbitrary-depth ordinary-funded and one-collision/actual-peak-funded source stacks cannot first-even into **any** positively lifted dirty B halt tower; more generally no internal factor `20 3^a 20 3^b 4` with `b<=8`. Exact/sound terminal image closure, no root-domain invariant or literal decision. [Checker](lifted-halt-ancestry.js), [receipt](lifted-halt-ancestry-certificate.json).

- [Raw period-three checksum](Checksum.md): an exact F4 conservation law for 1RA and 1LC, uniqueness within affine exponential state potentials, and infinite residue-class exclusions for arbitrarily deep halt towers. The other seven have explicit F0 defects. [Executable finite algebra](checksum.js). Not a complete separator.

- [Total recursive phase evaluation](RecursivePhase.md): arbitrary finite natural gap words, any number of simultaneous underfundings, exact first event or explicit ray, signed credit/cap and random-access clock. Strict rank descent on recursive suffixes, and a closed-form ray-wrapper law. [Solver](recursive-phase.js), [test](test-recursive-phase.js).

- [Double underfunding and authentic exclusion](DoubleCollision.md): common dirty halt cylinder, exact 55 odd returns and 21,088 successful primitive transitions; symbolic classification of an infinite two-parameter double-collision family, and all-nine all-time root exclusion of the base cylinder. Lifted towers remain open. [Code](double-collision.js).

- [Peak-credit composition](GeneralCreditLift.md): exact arbitrary-depth enclosing lifts around an internal underfunded collision, including F1 clocks, maximum-deficit extraction and an explicit unbounded family where endpoint credit understates the peak. [Code](general-credit-lift.js), [test](test-general-credit-lift.js). [Random-access compressed trace](CreditTrace.md) and exact first crossing locate arbitrary underfunded collisions; the [recursive evaluator](RecursivePhase.md) now executes their residual continuation without a fixed collision table.

- [Mixed dirty-stack first-phase clock](MixedDirtyClock.md): arbitrary depth, arbitrary outer counter, six independent inner tags with recursive signed budgets. Exact first-event kind, counts and endpoint for all nine, including the precise LC halt conditions. Phase-preserving slacks and random access reduce collisions to the existing exhaustive terminal languages. 39,258 direct first-phase and 163,800 partial-clock diagnostics passed; no root decision. [Code](mixed-dirty-clock.js), [test](test-mixed-dirty-clock.js).

- [Funded clean ancestry at arbitrary depth](FundedEvenAncestry.md): no ordinary-inner-funded clean source of depth >=4 can first-even into RB/LA7, or depth >=7 into LA5. Remaining funded LA5 sources reduce to explicit bounded-outer depth4–6 affine families; 25 of 251 depth4 lead families and 24 of 1,249 depth5 families already excluded all time by [the exact affine range filter](funded-affine-range.js). [Code](funded-even-ancestry.js), [certificate](funded-even-ancestry-certificate.json).

- [Correlated first-even ancestry](CorrelatedEvenAncestry.md): exact parametric laminar counter projection; all clean sources through depth three excluded as authentic immediately previous even boundaries for the three unbounded depth-three halt diagonals. Two diagonals have no such prepared predecessor, and the six singleton LA5 target exceptions are excluded by a finite monotone-span fence. Dirty or depth>=4 ancestry remains open. [Code](correlated-even-ancestry.js), [certificate](correlated-even-ancestry-depth3.json).

- [Exact ordered-copyless counter system](SymbolicCounterSystem.md): arbitrary 3-runs and high gaps, all nine literal maps, exact finite-control affine guards and order-preserving copyless cycle acceleration. Extended root alphabets are exactly bounded by 0..4 (0LC/0LE) or 0..5 (1LC). On a repeated d-counter control cycle the matrix stabilizes after d iterations, giving exact affine drift and guard exit. [Transducer](symbolic-gap-transducer.js), [cycle engine](ordered-counter-cycle.js). This is an uncounted canonical interface, not a root verdict.

- [All-nine structural odd-phase bounds](StructuralRankExtended.md): extends the six standard structural ranks to 0LC, 0LE and 1LC, with exact integer four-gram certificates. Every odd phase satisfies s(H)<=6s(G)+1 for 0LC, <=5s(G)+1 for 0LE/1LC; existing standard bounds are 3s+1 or 8s+1. This bounds counter dimension independent of run length, not authentic blank ancestry. [Verifier](structural-rank-extended.js).

- [Deep finite replay](DeepReplay.md): six standard variants, 10^214–10^240 exact canonical returns, reproducible endpoint hashes and separate diagnostic tests. No all-time verdict.

- [Counted double-ray clocks and nonregularity](DoubleRayWrapper.md): source-accepted arbitrary-length CreditTrace and OddTrace lifts, exact quadratic halting and first-even counts for six standard variants. The finite-DFA impossibility theorem is [source accepted](https://github.com/FlareZ123/bb6/actions/runs/47301948826). This restricts unrestricted prepared classifiers, not root-specific invariants.

- [Source-accepted canonical kernel and raw halting equivalence](GapLean.md): six standard literal variants, arbitrary finite natural gaps, exact counts, monotone span and full raw halting/nonhalting iff. [Accepted source run](https://github.com/FlareZ123/bb6/actions/runs/47276131004).

- [Nine-variant infinite depth-three range exclusions](DepthThreeRange.md): 3,737 bounded-outer nonsingleton cells excluded all time, exact unary rectangle/diagonal intersection, remaining lifted and correlated unbounded cells not excluded. [Driver](depth-three-range.js), detailed per-variant receipts linked in the note.

- [Infinite depth-three halt-cell ancestry](DepthThreeInfiniteAncestry.md): all 110 non-singleton 0RE halting cells with bounded outer counter 0..81 excluded from every authentic even boundary by exact previous-even ancestry; all inner rays are unrestricted. Superseded in part by the range intersections above; the remaining outer and arbitrary-depth cases are open.

- [Global monotone span and finite-target fence](SpanFence.md): arbitrary natural gap words, both return parities, all nine literal variants. A finite integer graph certificate proves nondecreasing span; exact short root prefixes then exclude all 4,780 singleton depth-three halting cells for all time. [Driver](span-fence.js), [receipt](span-fence-certificate.json).

- [Complete clean depth-three first-phase partition](DepthThreeFirstPhase.md): all nine bounded-outer regular-language receipts, 26,070 halt cells and 6,990 ray cells, plus the signed-lift unbounded complement. No restriction on inner counters. This is a prepared-word theorem, not root closure.

- [Double-ray collision and unbounded depth-three partition](DoubleRayWrapper.md): exact 25-return reduction on two independently unbounded counters, 35 exhaustive regular-language rounds for all nine variants, and explicit correlated large-counter halting families for 0RB/1LA. [Driver](double-ray-wrapper.js), [receipt](double-ray-wrapper-certificate.json). This closes the large-outer prepared-word classification, not authentic ancestry.

- [All-time exclusion of depth-two first-phase halts](DepthTwoHaltAncestry.md): all 110 halting parameter cells across nine variants excluded from all authentic even boundaries by ancestry depth 61. [Driver](depth-two-halt-ancestry.js), [receipt](depth-two-halt-ancestry-certificate.json).

- [Complete depth-two clean first-phase partition](DepthTwoFirstPhase.md): arbitrary natural m,x,y, all nine literal variants. Exact finite-language forward/backward classification plus signed lift for m>=88; 110 halting cells and 94 ray cells across nine variants. [Engine](depth-two-first-phase.js), [certificate](depth-two-first-phase-certificate.json). This is a prepared-word classification, not a blank-root decision.

- [All-time exclusion of the entire bounded autonomous three-counter halt region](BoundedHaltAncestry.md): all 123 cells with m<=89 (arbitrary third-counter rays and suffix), all nine variants. Descending exact/abstract ancestry languages, 1,107 empty intersections by depth 135. [Driver](bounded-halt-range.js), [image engine](inverse-exact-range.js). The unbounded lifted family is not excluded.

- [Complete shallow first-phase partition](ShallowFirstPhase.md): all depth-one clean words, including zero counters, never halt before first even; exactly three prepared infinite odd rays. 243 exact regular-language checks. [Code](shallow-phase.js), [receipt](shallow-phase-certificate.json).

- [Complete funded first-phase classification, all nine](FundedFirstPhase.md): exact LC halt iff for all outer counters and arbitrary depth k>=2; 112 exhaustive regular-language cases, 2,680 diagnostic comparisons. [Certificate engine](terminal-lc.js), [receipt](terminal-lc-certificate.json), [closed-form classifier](funded-lc-classifier.js). This subsumes the earlier partial LC small-slack cases, but does not close the root.

- [All-time exclusion of the common (12,2) prepared halt at even boundaries](InverseEven.md): exact previous-even overapproximation on arbitrary-natural-gap words. All nine have predecessor first-counter bounds 12→4→0→empty, with root excluded at each layer. This removes one genuine bad cylinder from every authentic even boundary, but not its deeper lifts or all other halts. [Certificate](inverse-even.js).

- [Universal odd-phase rank for the three LC/defect variants](OddRankExtended.md): shared nonnegative trigram rank, with strict drop >=172, extends the arbitrary natural-word odd-phase classification to all nine machines. [Integer graph certificate](odd-rank-extended.js).

- [Universal odd-phase rank for six variants](OddRank.md): a nonnegative bigram rank strictly decreases at every normalized odd return except the exact infinite-growth ray 3^n20. This gives a linear-in-gap-mass bound on every finite odd phase, for arbitrary natural words and deficits. [Integer graph certificate](odd-rank.js).

- [Zero-slack first-even safety for seven non-LC variants](TerminalSafety.md): arbitrary depth k>=2, ordinary inner budgets, arbitrary outer m. Signed shortages of up to three units reduce to finite regular-language emptiness, with at most thirteen additional terminal returns; gap-2 transfer extends 1LA to 0LE. No blank-root closure. [Certificate](terminal-safety.js).

- [1LC residue-five low-slack classification](LowSlack1LC.md): for k>=4, m=9q+5, q<=5^(k-1)-4, and all inner budgets met, first-phase halt iff both first and second inner slacks vanish. Exact first-event clock otherwise, 4,032 diagnostics. [Code](low-slack-1lc.js), [test](test-low-slack-1lc.js).

- [Minimum-slack LC halting cylinders](MinimumSlackHalts.md): five exact infinite families (all ordinary inner budgets met), including an entire outer-counter arithmetic interval for 1LC, plus a prepared 1LA infinite odd phase. Exact clock [executable](minimum-slack-halts.js) and [tests](test-minimum-slack-halts.js). No authentic-root verdict.

- [Arbitrary outer-counter collision clock](OuterCollision.md): exact modulo-nine deadline, all collision residues, complete first-even event for all nine with first-inner slack at least four; first-event theorem at slack one. Exact cost and endpoint, 3,048 deterministic diagnostics. [Executable](outer-collision.js), [test](test-outer-collision.js).

- [Complete autonomous three-counter classification](ThreeCounterClassification.md): full natural parameter cube, 8,355 exact affine cells, 24-row forbidden-cylinder table, excludes autonomous F1 for every middle counter x>=18; includes halts after even returns. Not blank-root closure. [Executable](three-counter-affine.js).

- [Counted gap/run laws](gap-run.md), [canonical return](section.md): complete paper-level derivation for 1RA,0RB,1LA,0RE,1LB,0RA. [section-rle.js](section-rle.js) and [section-affine.js](section-affine.js) implement exact compressed arithmetic.
- [1LC extended F/B scan](section-1LC.md): complete seventh map with right runs up to length3, generalized counted decoder. [section-1LC.js](section-1LC.js) contains the implementation and literal reference.
- [Double-gap normalization](section-defect.md): complete eighth and ninth maps with separations of one or two zeros; absorbs the unique 0LE early A1 path into a terminating left scan. [section-defect.js](section-defect.js) implements both and includes literal references.
- [Counter collision and two-counter prefix classification](CounterCollision.md): synchronized active stack deadline, nine exact collision residues and the complete two-clean-counter autonomous halt classification. [prefix-affine.js](prefix-affine.js) checks the finite and affine cases.
- [Borrowed counters and forbidden halt cylinders](BorrowedCounters.md): sharp local borrowing condition, exact clean-vector clock, common prepared halting cylinders and an arbitrary-depth tower. [borrowed-counters.js](borrowed-counters.js) and [test-borrowed-counters.js](test-borrowed-counters.js) implement and test the stronger exact recursion.
- [Nested five-return identity](nested-odd.md): arbitrary-parameter exact recurrence; valid for all nine by the extensions. [nested-odd.js](nested-odd.js) implements the recursive lift. [bulk.md](bulk.md) records earlier finite experiments.

Run `node replay-nested.js test` for deterministic diagnostics; `node replay-nested.js 0RE 24` reproduces the 10^24-return 0RE trajectory; replace 0RE with any of the nine F0 suffixes and exponent 18 for the 10^18-return results. The third optional argument is the direct-call budget. The driver reports a partial exact prefix if the budget is reached, never a false completed horizon.

## Main structural identity

For odd-output suffix returns S(U)=Q and n>=0,m>=3, the exact canonical return S satisfies

    S^5(3^n 20 3^m U) = 3^(n+6) 20 3^(m-3) Q,

with successful primitive cost c(U)+50n+10m+254. Iterating r all-odd suffix steps with m>=3r gives 5r exact outer returns and cost C_r(U)+r(50n+10m+254)+135r(r-1). Even suffix outputs and halt queries propagate after four outer moves with different exact costs. This is a symbolic identity for arbitrary finite suffixes and natural counts, not a sampled affine extrapolation.

At 10^18 canonical returns all nine finite trajectories remain live. 0RE reached 10^24. The 0RE/1LB pair has equal canonical endpoints at every gate t>=2 (+2 steps per gate for 1LB); 1LA/0LE likewise at every gate t=3 (+20 for 0LE). Every encountered F0 gap in the reported finite runs was 3; that is not an all-time invariant.

The unresolved mathematical task is to obtain a symbolic invariant of the recursive first-even map across arbitrary simultaneous inner deficits and dirty endpoints, and to establish an authentic-root invariant excluding future F1 queries (or a uniform finite-halting clock bound). In particular the prepared prefix 20 3^12 4 3^2 4 W forces F1 in all nine after 35 odd returns, so an invariant allowing arbitrary positive clean vectors is false. Raw and collapsed bounded-window closures and small raw-section affine rays have not yielded an inductive separator; do not mistake these failures for genuine halting evidence. An exact separator at the higher-level map could decide multiple machines together.

All counts exclude a future undefined instruction. The six standard canonical maps and generic finite regular checker are source Lean accepted as detailed above. The concrete indexed exclusion pilot proves twelve explicit unbounded-counter exclusions in 0RE; the remaining paper-level classifications and large JavaScript receipts are not thereby kernel-checked.

- [PostClean.md](PostClean.md): exact arbitrary-depth post-clean depletion transfer (all nine at odd depth, 0RE/1LB at even depth), partial and dirty clocks, 792 diagnostics; no root verdict.

- [PostCleanAll.md](PostCleanAll.md): even-depth depletion extended to every literal variant; exact output/cost/count/one F0 gate at t=3; extra slack guards for LC variants.

- [Opaque barrier shielding](OpaqueBarrier.md): extends inner-funded first-phase decisions to arbitrary suffix behind a positive gap-3 run at an internal gap-2 leaf; exact variant-specific depth thresholds, shallow seam exceptions, and conditional lifted-halt ancestry exclusion. [Executable](opaque-barrier.js), [certificate](opaque-barrier-certify.js).

- [Complete shallow opaque handoffs](OpaqueHandoff.md): 989 exact affine cells classify all remaining shallow terminal template outcomes and exposure prefixes; five exact counted suffix-transfer identities with parity switching, new wrappers and explicit B0 continuation. [Classifier](opaque-shallow-certificate.js), [transport](opaque-handoff.js).
