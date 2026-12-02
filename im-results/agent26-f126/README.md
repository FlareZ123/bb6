# F126: exact two-pass section reduction

**Machine** `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA`, historical family F126, zero-based representative 174 of `resources/11-29-2026-BB6_holdouts_515.txt`. No whole-machine classification is claimed. The strongest general reduction is the strict-growth normalized section, which isolates section availability as the only remaining sufficient hypothesis, with linear interior-size control and uniform head lifting. The odd-wide two-branch macro remains useful for efficient concrete iteration.

## Source results

- `F126GapDrain.lean` (d1aca7f, [source audit 46301862326](https://github.com/FlareZ123/bb6/actions/runs/46301862326)): arbitrary-tail parity rules for four preceding zeros; even unary length y adds six ones at cost 5y+8, odd y replaces it with 1^6 0^(y-2) 1^3 at cost 5y+10.
- `F126SweepTransducer.lean` (aeb237d, [accepted audit 46304124022](https://github.com/FlareZ123/bb6/actions/runs/46304124022)): 22 exact lemmas, including both left frames, short gaps, four-zero and implicit blank turns, arbitrary unary right sweeps, and B conversion.
- `F126RightPass.lean`, `F126LeftPass.lean`, `F126Section.lean` (f2db8f4, 9b7b4c7, 8429d91): arbitrary-length pass relations and section-invariant criterion. Local typechecking used a temporary interface stub for coverage dependencies; the real transitive [source audit 46304637410](https://github.com/FlareZ123/bb6/actions/runs/46304637410) succeeded. The full section criterion is now accepted.

## Strict-growth normalized section

[F126Normalized.lean](F126Normalized.lean), source commit [88465787](https://github.com/FlareZ123/bb6/commit/88465787ba565a93d832cf3cb443e8cc5e0f84f9), locally compiled with Lean 4.36.0-rc2 against the original accepted compiled dependency closure from [audit 46318463579](https://github.com/FlareZ123/bb6/actions/runs/46318463579), artifact 15332552189. All nine exported theorem audits contain only `propext` and/or `Quot.sound`. Fresh pinned source-closure audit dispatched.

Let y be the leading one-run length, initially **20 at primitive clock 374**, tape word [20,1,14]. For every completed ordinary Section, the left pass preserves or increases the oldest buffer atom n ≥ y−1. The final right-pass A action gives at least n+3 ≥ y+2 leading ones; its B action instead gives 1^3 0^(n−2) 1 T. For y≥20, set q=floor((n−10)/4), r=(n−10) mod 4. The established arbitrary-tail odd reset and even batch compose into the exact normalization
```
1^3 0^(n-2) 1 T -> 1^(20+6q) 0^r 1 T
cost = 151 + clock(8,q) = 151 + 108q + 15q(q-1).
```
The reset branch satisfies 3y ≤ 2y'+2; both branches give y' ≥ y+2. The indexed normalized reachability theorem gives y_i ≥ 20+2i. The theorem `never_if_sections_total` connects the single remaining hypothesis (existence of an ordinary Section at **every normalized reachable word**) to original-machine NeverHalts. This eliminates the need to prove growth or handle transient three-one heads in the all-time invariant. It does not establish availability of the ordinary Section, hence does not decide F126. The remaining obstruction is short-gap interior runs, in particular repeated F1 shortening.

## Interior-size control and uniform head lifting (source accepted)

- [F126Length.lean](F126Length.lean), source commit `697c7c3a6ccde4ef08dcfa1e87d2ae99bfea05c1`, accepted [audit 46744508653](https://github.com/FlareZ123/bb6/actions/runs/46744508653). Charge each buffer atom n by n+1, including the oldest. For left input suffix L and buffer ns, output base and buffer buf, input mode m and final phase p, the identity is |base|+mass(buf)+bit(p)+bit(m)=|L|+mass(ns)+3 or +7. Right pass satisfies |out|+(bit(p)+|buf|)%2=|base|+mass(buf)+bit(p). Consequently every ordinary Section adds exactly 2,3,6, or 7 tape cells. After reset normalization the interior (all tape cells except the leading unary head) grows by at most ten cells. The authentic root gives **interior(w_i) ≤ 15+10i** and |w_i| ≤ lead(w_i)+15+10i at every OddReach index i. This controls the non-head data independently of the size of the growing unary head; it does not assert totality.
- [F126HeadLift.lean](F126HeadLift.lean), source commit `0c1d82b0ab721dd79c940ed434748b45fd463c04`, accepted [audit 46745125814](https://github.com/FlareZ123/bb6/actions/runs/46745125814). The left scan commutes with adding d to its oldest buffer atom; the right scan lifts by adding d to the leading run in a direct section or to the emitted positive gap in a reset section. Hence a checked small-head Section lifts by 2d extra initial ones with precisely those output changes. `grow_direct` and `grow_reset` are source-level lifting theorems, not extrapolated simulations. This enables compact certificates in which the large head is carried as an integer, while the actual section proof uses a small head.

## Primitive clock and executable source bridge (accepted)

- [F126ClockBound.lean](F126ClockBound.lean), source commit `ff54047fc9837c5c164703a151b4c799b940e3a8`, [audit 46747372197](https://github.com/FlareZ123/bb6/actions/runs/46747372197). Charge two extra cells per left-pass buffer atom; the exact left clock plus 2|buf| is at most 4|L|+2|ns|+14. The right clock is bounded by mass(buf)+2|buf|+1 in phase A and +3 in phase B. Combining with the length identity gives ordinary clock ≤5|w|+22; on the genuine orbit this is ≤30h. The reset clock is paid by the increase in the square of the head. For every completed normalized root prefix with current head h, there exists a primitive clock t with **t+3226≤9h²**. No statement about unavailable next sections is implicit.
- [F126RunModel.lean](F126RunModel.lean), source `317a9a6eb6b7e1b9fec2616a9c8eea5ac8f0f1cb`, [audit 46747043973](https://github.com/FlareZ123/bb6/actions/runs/46747043973): integer-run left scan and right pass are proved sound against the original source relations.
- [F126RunOrbit.lean](F126RunOrbit.lean), source `d33c48305d6a269c02cf83ad45dde9bafb628786`, [audit 46749277662](https://github.com/FlareZ123/bb6/actions/runs/46749277662): deterministic compact evaluator with the exact forced reset bit; `ordinary_sound`, `next_sound`, `walk_sound`, and `root_walk_sound` link successful finite computations to the source machine. A subsequent optimization `f099a40` avoids scanning the unchanged suffix in the leading-run guard; that revision is accepted in the transitive prepared-family audit below. The evaluator's failure is not automatically a proof of halting.

## Forced-bit experiment

[exact_batched_orbit.cjs](exact_batched_orbit.cjs) uses a persistent typed run stack and exact BigInt head arithmetic. Within a batch of B resets, represent the current head coordinate as Q·2^(B−j)·3^j+v, with j resets executed. The omitted term is even for j<B, so each reset parity is exactly v mod 2. Direct increments affect v alone; reconstruct the full integer at batch boundaries. The direct and B=512 versions matched after 1,000 normalized sections.

Actual JS experiment, B=4096, 20,000,000 completed normalized sections from genuine u=12: 18,966,722 resets and 1,033,278 direct steps; final head coordinate bit length 11,094,825, low 128 bits 0x2537b9eecd0f34f2f4aa5e94794339bf; 3,644,303 interior pairs and 87,302,175 interior cells. Maximum crossing count 4. F1 debt counts: 1,989 first hits, 1,986 second hits, no third hits. Minimum surviving target length 4. First F1 at normalized index 9,964 (one preceding crossing, remaining length 11); next at 9,965 (zero crossings, remaining 10). First length-4 survivor at index 20,736. These are experimental counts, not a proof of unbounded availability. The later script revision adds defensive assertions and an additional statistic not measured in that run.

## Arithmetic description

Use nearest-head-first run lengths [y,g,x,...] (ones, zero gap, ones, ...); rightBlank is A on the first blank beyond the rightmost one. At raw clock 40 the root is [3,2,6]. For y even >=4 start frame A with buffer [y-1]; odd y>=3 start F with buffer [y]. The left frame stores a buffer of unary runs separated by singleton zeros.

For a finite short gap g and next ones length x, the following cases cross the gap and all x ones. Write x=need+2k+odd, where odd is 0 or 1. Prepend base+2k to the buffer, with an extra run 2 immediately after it only in the indicated cases. Next frame is F when odd=0, otherwise A.

| frame,g | need | base | extra | clock before parity sweep |
|---|---:|---:|---:|---:|
| A,1 | 3 | 4 | none | 8 |
| A,2 | 4 | 3 | 2 | 10 |
| A,3 | 2 | 2 | 2 | 7 |
| F,2 | 4 | 5 | none | 8 |
| F,3 | 2 | 4 | none | 5 |

Add 8k+odd steps for the remainder. The scan stops at A or F with at least four zeros, at implicit blank, or F with a one-zero gap. A turn consumes four zeros, writes six ones at the left base, increments the first buffer count by one, begins A-right. F four-zero turn consumes four zeros, writes five ones at the left base, begins B-right. F one-zero turn consumes the first one of the next left block, leaves three ones then gap1 then its remaining x-1 ones, begins A-right. Handle implicit left blank directly. All local atoms permit arbitrary untouched tape tails.

Right phase processes buffer nearest first. A preserves the next n ones; B consumes n>=2, adds one to the prior left base, and prepends three ones with a zero gap of length n-2 (merge if zero). Alternate A/B; the terminal blank is handled exactly. See `section_exact.py` for the clock and normalization formulas.

## Additional accelerated rules

- `F126EvenBatch.lean` (f708ff2, [audit 46305017495](https://github.com/FlareZ123/bb6/actions/runs/46305017495)): q four-zero drains at even y=4+2k produce y+6q and consume 4q zeros, with exact clock q(10k+28)+15q(q−1). Source audit succeeded.
- `F126OddReset.lean` (3cb24f3): for any untouched tail, top 1^3 followed by eight zeros becomes 1^20 in 151 raw steps. [Source audit 46305109077](https://github.com/FlareZ123/bb6/actions/runs/46305109077) succeeded.

## Exact odd-wide macro (source accepted)

[Source audit 46318463579](https://github.com/FlareZ123/bb6/actions/runs/46318463579) accepts the clocked arbitrary-tail theorems `F126OddWide.wide_one` and `wide_three` at source commit `dcf0de55eddc9e71ef6075b36cbece7956e26adc`. The generic `cross_exact` and `right_exact` expose the primitive clocks of the previously existential pass relations.

In nearest-head-first run notation, assume h=9+4q+2r, r∈{0,1}, x even and x≥4, g≥4. Put Y=20+6q and H=Y−3. The exact transitions, with arbitrary suffix T, are:

- r=0: [3,h,x,g,z,T] → [3,H,x+8,g−4,z,T].
- r=1: [3,h,x,g,z,T] → [3,H,6,x−2,6,g−4,z,T].

For g=4, delete the zero-length gap and merge adjacent one-runs. No assumption on z or T is required. The exact primitive clock is 151 + 108q + 15q(q−1) + 5Y + 5x + (7 if r=0 else 13).

Apply the 151-step odd reset and q even drains, leaving [Y,1+2r,x,g,z,T]. The r=0 A1 crossing leaves A with primary buffer x; A turn increments it, and the right pass preserves x+1 then converts Y−1. The r=1 A3 crossing leaves F with buffer [x,2,Y−1]; the right pass converts x, preserves 2, then converts Y−1. The source theorems include all clock contributions.

In consecutive wide steps the front recurrence is autonomous: q'=2+floor(3q/2), r'=q mod 2. Equivalently u=q+4 evolves as u'=floor(3u/2). Any all-even streak of u ends after exactly v₂(u) transitions, since each even transition multiplies by 3 and divides by 2. This bounds each consecutive r=0 streak but does not prove continued macro applicability: r=0 consumes four zeros from g; r=1 inserts a new gap x−2 and pushes the old suffix further left.

The independent `odd_wide.py` reproduces the macro and tests literal primitive steps. In an independent JavaScript simulation, 512 test cases matched exactly and 27,870 of 30,000 accelerated iterations used the wide macro, with a longest consecutive block of 1,041. The first authentic input was [3,71,6,36,6] at accelerated iteration 26. These are experiments, not all-time guarantees. Most observed exits have second gap g=2, with occasional odd x after an odd interior block merges. A complete induction must cover both.

## Reproduction and remaining obstacle

Run `python im-results/agent26-f126/section_exact.py --sections 10000 --check 1000` (Python 3.11+). 1,000 independent literal zipper checks matched both raw clock and tape. The 10,000 batched sections from root gave:

- clock 588 decimal digits, prefix 15099251136886270126;
- SHA-256 of decimal clock: 2bb52ef8a0170eb1fead6d6e39d537d45576e25abfe6383ec99e9640c0942acb;
- SHA-256 of compact JSON [clock,run-word]: 67f748ab9567469ff814e8de889458376e65c1ff7355d790d84f6e4b126ca1e8;
- maximum and final run count 645.

This is finite computational evidence, not a nonhalting proof. The simulator returns None for insufficient short runs, not necessarily a halting decision. For a whole-machine result prove `Section` closure of an invariant containing root, then apply `never_of_section_invariant`.

Do not restart naive simulation or assume every interior block stays even. At 438171 in a separate 1M-macro run an odd interior length 19 appeared; later length 11 appeared. The F1 turn shortens an interior run by one; repeated short-gap interaction is the mathematical obstruction. Broad arbitrary-even-tail invariants are not closed at every section. Bounded run-length residue abstractions with two-stack ngram refill and section-level k-gram saturation did not close (small unsafe artificial branches or resource limit). A better direction is regular-language post-image for the entire run-word transduction with phase-sensitive automaton state merging, or a structural invariant tracking the F1-turn debt. Streaming transduction is possible: process the left scan buffer in reverse buffer order, guess parity of its first right-sweep phase, alternate phases and verify the guess at the turn; output counts via affine shifts, merging adjacent ones across zero gaps. This avoids two-stack abstraction losing prefix correlation.


## 2026-12-01 — accepted source reductions and a decisive obstruction

The machine remains unresolved. The following advances are on the actual source-linked section relation, not inferred from bounded simulations:

- [F126Normalized.lean](F126Normalized.lean), audit [46732325447](https://github.com/FlareZ123/bb6/actions/runs/46732325447): `section_growth_odd`, `reset_odd_gap`, `OddReach`, and `never_if_odd_sections_total`. Every reset converts an unchanged odd oldest atom; after normalization its emitted gap is 1 or 3. No even-gap merge needs to be included in this branch.
- [F126FreshBlocks.lean](F126FreshBlocks.lean), audit [46735045802](https://github.com/FlareZ123/bb6/actions/runs/46735045802): `right_fresh` and `section_fresh` show that each complete newly created inner one-run has length at least six. A residue is the unchanged suffix after a wide turn, empty on a blank turn, or the suffix after an F1 turn removes one one and leaves gap one. Therefore the safety obligation can be concentrated on repeated F1 shortening of surviving marked blocks.
- [F126ShallowF1.lean](F126ShallowF1.lean), audit [46733211355](https://github.com/FlareZ123/bb6/actions/runs/46733211355): exact arbitrary-tail F1 equations for zero/one preceding crossing and a strict prefix rank 0–3. The chain of consecutive shallow hits is bounded by three; this is **not** a universal bound on F1 debt when deeper hits or intervening sections occur.
- [F126HeadArithmetic.lean](F126HeadArithmetic.lean), audit [46735615403](https://github.com/FlareZ123/bb6/actions/runs/46735615403): write u=floor((y+5)/2), so the oldest atom is 2u−5, and the head is 2u−4 (A/even) or 2u−5 (F/odd). Root u=12. In every reset, the new coordinate is **3 floor(u/2)** and the emitted gap is **1+2(u mod 2)**. In the direct branch, if the new head is 2u−5+D, its coordinate is u+floor(D/2) and its parity is (D+1) mod 2. This retains the crucial arithmetic correlation that free resets discard.

### Independent reset choices are not a sound totality target

The exact arithmetic relaxation retaining all interior run lengths but replacing the actual reset law by a free choice of gap 1 or 3 has a reachable unsupported section. Reproduce:

```sh
node im-results/agent26-f126/deep_f1_nondet_witness.cjs
node im-results/agent26-f126/nondet_reset_counterexample.cjs
```

The latter checks a complete 2578-section root replay. At section index 808 an F1 hit with two preceding crossings reduces a marked run of length six; later hits at indices 2575, 2576 and 2577 reduce it from five to four to three to two. The final relaxed word starts with even head, gap one, run two, gap 302, run six. A1 needs three ones. Both choices are unsupported. This is a counterexample to **totality of the independent-choice relaxation**, not a halting witness for F126. Indeed the witness already chooses gap 3 at the first reset, where actual u=12 forces gap 1.

The exact-unary streaming transducer, regular post-image, prefix abstractions, modular run grammars and ICE experiments are preserved here for reuse, but **do not resume a closure search for the free-reset model**: any sound invariant containing its root and closed under all such choices necessarily contains the counterexample. Eight million random relaxed sections did not find this obstruction; targeted marked-block search did. The stronger prepared-family replay below now verifies the same shape trace under exact integer reset bits, and ends at an original-machine E0 gate.

Recommended next approach: retain the exact integer head coordinate in the streaming section transducer, separate the finite tape rewrite from the arithmetic update, and derive a marked-block debt bound conditioned on the forced reset sequence. The exact head coordinate and fresh-block theorem supply the appropriate starting lemmas. Avoid a merely larger finite residue abstraction that independently guesses discarded high bits without proving the required correlations. No BB(6) cover or holdout count has changed.


### Arithmetic consequence for future abstraction design

For a fixed finite interior rewrite trace with k resets, each intervening direct head update has the form u↦u+a (a determined by the trace), and each prescribed reset bit b has the guarded update u↦3(u−b)/2, u≡b mod 2. Maintain u=(3^j u_initial+C)/2^j after j resets. Direct updates add 2^j a to C. A reset of bit b requires 3^j u_initial+C≡2^j b mod 2^(j+1), then replaces C by 3(C−2^j b). Since 3^j is odd, each reset fixes exactly one additional low bit of u_initial; the resulting trace determines a unique residue modulo 2^k. This derives the unique necessary residue. The sufficient lifting direction is now source-accepted by the following generic theorem. Thus finite reset words alone cannot yield a uniform forbidden-pattern argument over unrestricted initial heads; the actual root or a nontrivial head/tape correlation must be retained. For the concrete root, compare its u=12 to the accumulated required residue as soon as a trace prescribes a reset.

## Infinite prepared halting progression (source accepted)

[F126TraceLift.lean](F126TraceLift.lean) and [F126PreparedWitness.lean](F126PreparedWitness.lean) are accepted at source `6032e5c23cac78e6662a8d349294b119b6369bdb`, [transitive source audit 46751326038](https://github.com/FlareZ123/bb6/actions/runs/46751326038). The generic `next_lift` carries a direct coordinate increment d unchanged and a reset increment 2d to 3d, while keeping the entire interior rewrite identical. Hence a successful countWalk trace of k resets has an original-machine execution for every initial coordinate offset 2^k d, ending at offset 3^k d. This is a source theorem rather than a prediction based on the abstract reset rule.

The 2578-section relaxed counterexample prescribes 2476 resets. The unique compatible residue r in [0,2^2476) is the explicit integer in `F126PreparedWitness.seed` (2476 bits). Starting from the *same* [gap 1, run 14] interior and an even head with coordinate r, 41 checked chunks using kernel `decide` give the genuine deterministic trace to the final configuration with even head, gap1, run2, gap302, run6, etc. The exact suffix-parametric E0 gate then supplies `prepared_halting_family`: for every natural d, the original partial machine halts from the prepared configuration with coordinate **r+2^2476 d** and that same interior. Its endpoint coordinate before the gate is terminal.u+3^2476 d (terminal.u has 3924 bits).

This proves that no uniform claim of survival based only on the normalized root interior and a sufficiently large unrestricted head can hold. It does NOT prove blank-root halting, nor BB(6) attainment: r is odd and the genuine u=12 is even, so the trace is incompatible at the very first reset. Any nonhalting proof must retain some genuine arithmetic head/tape correlation. The earlier finite relaxation obstruction is subsumed by this stronger original-machine family. The unused legacy lemma `F126SmallGap.f2_one_wide` failed source compilation; the exact even-tip gate is isolated and reproved within F126TraceLift to avoid that unrelated dependency.

## Source-accepted shallow and deep marker safety

F126ShallowSafety.lean source 92d5a1fedeb484e34682eae9352c1648a66575df, audit 46752528289: rank zero crosses immediately; positive rank hit strictly decreases rank while preserving x≥3+rank. F126RunTotal and F126ShallowClosure are now transitively source-accepted by [audit 46762990692](https://github.com/FlareZ123/bb6/actions/runs/46762990692). The earlier no-deep sufficient condition is experimentally false and superseded by the stronger result below.

**[F126DeepBarrier.lean](F126DeepBarrier.lean), source 8a3a188c814abf337db8dc402b4f2c443207d108, audit 46762990692 (success):** for F1 buffers [oldest,6,2,a] and [oldest,2,6,a], oldest-first, with fresh target x≥6 and long suffix, the resulting marker satisfies an extended safety predicate. The first buffer produces prefix (b,a+14) and target (1,x−1); the second produces (b,6),(4,a+4),(1,x−1), where b=1+2(u mod 2), new head coordinate 3 floor(u/2). For the second form, gap-three at the front restores the barrier with its second run increased by six; gap-one collapses it into a single protected prefix increased by fourteen. Neither postponement shortens the marker. Arbitrarily many postponements are safe; no bound on their number is needed. The source theorem `never_if_deep_allowed` proves NeverHalts for compatible machines conditional on classifying every reached Safe word into the previous Allowed cases or these two FreshDeep buffer cases. **The remaining reachability classification is unproved; this is not a blank-root decision.**

### Exact orbit evidence and faster head arithmetic

30,000,000 sections: 28,447,036 resets, 1,552,964 directs, 5,463,443 pairs, 130,935,231 interior cells, head bit length 16,640,453, low128 bb3822612f338bc8c631ce84f4a6ef3a, checksum 778168675, maxCross4, max reset zero streak21. F1 depth histogram [2987,3000,7,0,...], debt histogram [0,2999,2995,0,...], max debt2, minimum surviving target4. All seven deep hits depth2 and fresh. Rows (i,x,buffer oldest-first with dummy19, old low16):

|i|x|buffer|low16|
|---:|---:|---|---|
|509520|12|19,2,6,22|016f|
|3408719|12|19,2,6,8|d084|
|10750519|12|19,2,6,28|df1e|
|18242732|6|19,6,2,6|e492|
|18811930|6|19,6,2,20|a39b|
|20738083|6|19,6,2,20|4c8d|
|28765174|6|19,2,6,22|a38e|

[recursive_orbit.cjs](recursive_orbit.cjs), source 31343cad4fe161cc5225d4fbcccc0c6f637786f4, reproduces these exact aggregate values, with zero uncovered deep hits and zero guard exits. Recursively write U=Q2^k+v. After j≤k resets, the omitted high part is Q2^(k−j)3^j; direct additions preserve this difference. Consequently all k reset choices are computed with exact small-coordinate arithmetic, and the full integer is restored at each recursive join. Packed 16-bit gap/run fields with sparse overflow and sparse marked debt allow substantially larger experiments. Two leaf sizes agree at 2000 sections; an independent non-packed evaluator agrees at 1M; the previous batched evaluator agrees at 30M. Code Mode time 56.3s for the latter (previous environment 151s, not a controlled benchmark). Reproduce with `node recursive_orbit.cjs 30000000`. A bounded 400M experiment was dispatched in [46762760167](https://github.com/FlareZ123/bb6/actions/runs/46762760167), using the existing manual affine dispatcher. Its results were committed as `experiments/recursive-46762760167-1.json`; see the 2026-12-02 analysis below. These finite experiments are not kernel-certified reachability proofs and must not be extrapolated to all time.

Next mathematical target: identify the exact upstream arithmetic required for the dangerous longer barriers in the prepared halting witness, and derive local conditional halt/escape theorems rather than assume only the two safe deep shapes ever occur.


## 2026-12-02 — multiple markers and arithmetic trap

The 400M-section exact experiment (run 46762760167, saved JSON above) reports 379326594 resets, 20673406 direct sections, 72821905 run pairs, 1746241909 interior cells, head bitlength 221891837, low128 `21190971d8e8f7c0c40b1daf680371d`, checksum -1767373927. There are 65 depth-two hits, 53 outside the previous deep guard, and 336316436 sections outside the one-marker guard. Up to four shortened runs coexist. No third hit or target shorter than four observed. This decisively falsifies the proposed global one-marker reachability condition; the accepted local barrier lemmas remain valid. First longer barrier at i=63683564: buffer [19,2,20,8], old head low16 2a94, target6. It creates (1,6),(18,12),(1,5), but the head valuation is 2 rather than the required 6. Other new middle atoms include 30 and 14. Do not treat empirical marker debt as an invariant.

New source work (audits pending):
- [F126DangerousBarrier.lean](F126DangerousBarrier.lean), repaired at 20a06519478d7e2c2d646a4ca1a312733082cde2: conditional arbitrary-q prepared halt, starting with (1,2l),(4q+2,2a),(1,5) and u=2^(q+1)(2d+1). The q zero-reset drains and three subsequent shortening sections reach the E0 gate. No claim of actual blank-root reachability.
- [F126DangerousUpstream.lean](F126DangerousUpstream.lean), 2b4952a63433d3096f804b834ed2c41640583811: two fresh-target predecessor cylinders, mode A, (3,4(q+1)),(3,2k),(1,6) or (3,4q+5),(1,2k+1),(1,6), positive suffix, initial u=2^(q+2)(2d+1), produce the dangerous barrier. This is a sufficient arithmetic halt pattern to search for in the authentic orbit; audit 46797666017.
- [F126MultiMarker.lean](F126MultiMarker.lean), 193924b8e083951b7aa1311310e3baad89b399b5: candidate inductive floor predicate for arbitrarily many markers. Floor k means all gaps positive, all runs ≥k, and every run <6 has incoming gap1. Proposed residual dichotomy: either floor k persists or the scan has shortened a target k to k−1. For floor3 every scan is total. Consequently ruling out F1 hits on length3 suffices for nonhalting, without proving any bound on number/depth of markers.
- [F126FailureGate.lean](F126FailureGate.lean), e8a59674d92495e3c94aa1bd96fa75d0aa910da1: candidate source bridge for failed compact scans on floor2 words, including arbitrary crossed prefix and implicit blank after A1 length2. It avoids claiming that unsupported singleton cases are halts. Transitive audit dispatched.
- [frontier_orbit.cjs](frontier_orbit.cjs), 5a728b29e76034ac5cad54f8ccd0ad0cd906f9e8: packed byte pairs with sparse overflow, resumable exact binary checkpoints, low-bit recovery across all omitted recursion frames, exact critical valuation diagnostics. 1M cross-check agreed with the prior evaluator in all 16 compared fields. Manual run [46798164062](https://github.com/FlareZ123/bb6/actions/runs/46798164062) targets 1.6B sections and compares the 400M checkpoint before retaining the new frontier. No claim of completion until actual results.

The new target is an authentic critical valuation witness or a proof forbidding one (and other short-run gates), rather than another finite-state search that discards arithmetic correlations. No BB(6) classification or global Cover count change.
