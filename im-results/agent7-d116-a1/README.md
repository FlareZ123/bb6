# Agent 7 — D116 A1 frontier reduction and counterexample-guided search

Target: `1RB---_1RC1RE_0RD1LD_0LD1LE_1RF0LE_0RC0RA`, final unresolved D116 manual leaf. The existing original-source token and AOK reductions remain the accepted baseline; no bank decrement is claimed here.

## New independent frontier data

From blank, the first new left frontier is E at position -1 after 7 primitive moves, scanned word `001` followed by zeros. A 100,000,000-step exact primitive run has 8,403 new left-frontier visits, all in E, 1,494 distinct crossing histories (including empty and EE), 1,778 local rows. The longest observed history is 46, first at step 28,705,724; this is a finite observation, NOT a global bound. Every collected row passed an independent local chronological move check for the original literal.

Reproduce with:
```sh
g++ -O3 -std=c++17 frontier.cpp -o /tmp/d116-frontier
/tmp/d116-frontier 100000000 /tmp/d116
python3 frontier_search.py /tmp/d116 -k 6 --iters 100
python3 frontier_search.py /tmp/d116 --preimage 2 --limit 30000
```

The Python driver packages the independently tested algorithms from this checkpoint; the standalone packaged CLI has not yet been rerun. No external dependencies.

## Exact padded-domain and image method

Reuse the local chronological execution lemma in [CrossingFrontier](../agent38-raw43-pair/CrossingFrontier.md): valid local rows compose to a genuine finite E-to-E new-left-frontier return when exterior histories are EE and empty. The outgoing frontier word is a zero prepended to the row output. For a finite row set T, its input domain D(T) is a regular language: accept a word if a chain from EE can reach empty after reading that word and arbitrarily many additional zeros. The zero-input backward closure of the empty history is the NFA accepting set. For a DFA language L closed under appending zeros, domain inclusion is exactly a reachable product test with subset states of T. Image inclusion is another finite product test with two DFA states and one history; it checks every complete row chain from an accepted padded word, including its initial output zero. If L contains the actual seed, is zero-padding closed, and satisfies both inclusions, the frontier lemma proves nonhalting. This is a sufficient certificate, not a claim that one has been found.

A useful alternative: for a zero-padding-invariant regular language L, construct P(L) as the exact padded preimage under T by projecting the product of T and the output DFA, starting the latter after the prepended zero. Take backward zero closure of the accepting product states before subset determinization. Starting with all words, P^n(all) gives the finite-row n-return viability language. By induction the chain is decreasing, and a seed-containing fixed point yields an invariant. A finite strict iterate is not sufficient. In this experiment P(all) had 1,494 reachable product states, 2,941 subset states and 2,891 minimized DFA states, accepting the seed. P^2 exceeded the 30,000-product-state exploratory limit.

## Counterexample-directed row expansion

A k-bit suffix-context automaton was learned from all frontier words (with initial-prefix distinctions and trailing-zero closure). The first domain counterexample at each tested k = 8,12,16,20,24,28,32,40 genuinely returns E; e.g. k=8 admits `01010000101001`, returns in 135 steps with word `0001010000010100010100`. Thus absent rows alone do not witness actual failure. The row learner simulates uncovered accepted words, adds valid local rows and learns the output word; for an image counterexample it learns the output. It rechecks both inclusion obligations. k=6 reached a real **prepared-tape** hole after 12 row-expansion iterations: E at left blank, word `000101000010000101101` followed by zeros, 92 defined moves then A1 at position 18. This is not a blank-tape halt or a reachable-state claim. It demonstrates that blindly enlarging a short-context language is unsound as a proof strategy. The exact word is reproducible with simfront. k=8,12,16,24 survived bounded expansion tests (254,207,153,77 row-expansion iterations respectively in the exploratory driver) without closure. Do not equate timeouts with impossibility.

## Other explored routes (not certificates)

A counterexample-guided right-stack abstraction with exact unbounded left PDS can refine spurious traces by composing partial prefix maps pT -> qT and adding their exact regular weakest preimages; it avoids the earlier fixed-depth suffix aliasing but grew to over a thousand DFA states without closure. Alternating one-stack pre*/post* saturation, preserving the other stack's DFA state and the finite correlation relation, improved the cap-5 level-1 abstraction to 93 left states, 76 right states, 5,075 allowed pairs, and 16 bad pairs. These remain bad abstract pairs, not actual halts. Full marked-word regular reachability with bounded-tail state merging also introduced spurious grammar violations. None of these methods should be described as a completed invariant.

Next: seek a structural grammar or a parametric crossing-history transducer rather than repeat the same fixed-width local-factor searches. The frontier words alternate leading 001 and 010 in 8,388 of 8,403 observed cases; this is a clue only. Continue to require exact seed, domain, and image closure before proposing source acceptance.

## Clipped-token proof bridge (Lean 4.36.0-rc2)

[D116A1Cap.lean](D116A1Cap.lean) adds the actual clipped relation, clip-step simulation, reflection of step existence, and universal-closure invariant lifting. It does not assert existence of a closed finite-automaton invariant. For K≥4 the class K contains every n≥K. Subtractions therefore branch over every K−d≤c≤K; a finite-state proof must establish all those branches, not pick a convenient one. The local kernel check of clip_step, cap_total, and liftInvariant against an exact standalone copy of the imported token declarations succeeded (only propext, Classical.choice, Quot.sound). The final capped_never uses the already accepted original-machine conditional_never. Full original dependency closure and this last declaration still need source acceptance; the subsequent obstruction audit imports this bridge. Do not count this as a roster reduction.

Backward whole-marked-word regular reachability has also been explored. With cap 5, exact 20-round predecessor saturation reaches a 4,205-state minimal DFA and excludes the seed. Widening by equal acceptance on all suffixes of a finite negative sample is sound for preserving that sample's exclusion: by induction on the suffix length, every transition in the NFA quotient preserves evaluation of the remaining tested suffix. Unlike arbitrary k-tail merging, this uses actual trajectory-dependent tests. For cap 7 and 5,000 authentic macro configurations, 33 iterations completed without a sample hit, with 1,720 DFA states at the final exploratory limit; closure did not hold. A cap-5 run encountered a spurious sample intersection due to nondeterministic cap branches. This is a potential separator discovery method, not itself a proof.

## Finite reverse-DFA proof interface (D116A1Summary.lean)

A certificate is two deterministic bottom-up stack automata with finite state sets `Fin m`, `Fin n`, empty-stack states, push transitions, and a Boolean accept relation on the control mode and both state summaries. `Summary.Safe` excludes every dead local prefix. `Summary.Closed` checks each of the fifteen capped rewrite families for all possible tail-state pairs and capped boundary values, including the empty vs nonempty bump case. No stack-length bound occurs. In particular both nondeterministic boundary subtraction cases are universally quantified. All obligations are finite and decidable; `Summary.check` returns the conjunction with seed acceptance. `check_sound` proves that a passing check supplies a genuine inductive invariant of the original **unbounded** token relation. The final `summary_never` composes it with the original-machine conditional theorem.

Local Lean 4.36.0-rc2: all core definitions, `accepted_guard`, `accepted_step`, `summary_lift`, decidability instances, and `check_sound` compiled against the exact standalone source token declarations and checked cap bridge. Printed axioms [propext, Classical.choice, Quot.sound]; no sorry. A one-state all-accepting candidate was rejected by the kernel's `by decide`. The final original-machine composition needs the shared source-closure gate. No actual passing D116 automaton is claimed.

This interface is useful for independent synthesis: for any two fixed automata, compute the least seed-containing relation satisfying the implication constraints; either it avoids Safe-forbidden pairs and is a certificate, or the bad pair yields a refinement witness. The universal constraints also apply to unreachable summary states, so they are sufficient rather than necessary. This is a genuine finite target, not a bounded trajectory check. The next search should focus on a passing relation, not recreate the proof interface.

## Proven obstruction to coarse caps: 4, 5, 6

**Do not spend further synthesis effort at K=4,5,6.** An exact BFS on the nondeterministic capped relation (persistent interned stack words, no automaton approximation) found these paths from the clipped blank seed to A with right prefix [1,1,0], which has no CStep successor:

| K | macrosteps | non-default branch choices | discovered states at detection |
|---|---:|---:|---:|
| 4 | 138 | 9 | 2,250,955 |
| 5 | 727 | 11 | 1,274,428 |
| 6 | 6,752 | 14 | 6,893,779 |

These are counterexamples to the **abstract cap model**, not to original-machine nonhalting. An arbitrary seed-containing universally CStep-closed invariant with an outgoing step at every member is impossible at these caps, irrespective of representation or automaton state count.

D116A1CapObstruction.lean defines a proof-carrying successor selector, and proves `cap4_impossible`, `cap5_impossible`, `cap6_impossible` using ordinary kernel `by decide` on compressed choice paths (no native evaluation axioms). Local Lean 4.36.0-rc2 with exact standalone token declarations and checked cap bridge: all three theorems compiled, printed axioms [propext, Quot.sound]. **Original-source closure passed** in [run 47722244387](https://github.com/FlareZ123/bb6/actions/runs/47722244387) at commit `4aa58be8656a7d65eb7ec6083a0156d28d926610`. The source paths use only 9,11,14 non-default choices, respectively.

Reproduce independently:
```sh
python3 capwitness.py capwitness.json
g++ -O3 -std=c++17 capreach.cpp -o /tmp/capreach
/tmp/capreach 4 8000000
/tmp/capreach 5 8000000
/tmp/capreach 6 8000000
```
For K=7 and 8, ten million expanded states each did not find a dead node (respectively 10,000,184 and 10,000,015 discovered); that is a search limit, not a proof of safety. Future exact-capped synthesis should start at K>=7 or use a richer abstraction retaining correlations between repeated boundary choices. The exponential growth of spurious choices suggests precise handling of large runs, not merely larger automata.


## Unclipped run record
`true_tokens.cpp` uses the deterministic source token rules without clipping. Compile with `g++ -O3 -std=c++17 true_tokens.cpp -o /tmp/d116_true`; run `/tmp/d116_true 3000000000`. Observed 3,000,000,000 macrosteps without a dead configuration; max token 8, max L length 44,355, max R length 44,388. First token records: 1 at step 1, 2 at 3, 3 at 7, 4 at 15, 5 at 62, 6 at 2624, 7 at 219825, 8 at 6195604. This is finite token-model evidence, not a global bounded-value or nonhalting proof. K>=9 would avoid nondeterministic boundary subtraction on that whole observed true trajectory. It does not exclude other abstract paths.

## Exact unbounded unary representation and whole-phase language (2026-12-07)

Represent A/E token configurations by `#(bl^x)*M(r^yc)*$`, where left tokens are far-to-near, right tokens near-to-far, x>0 and y>=0. No finite cap is used. [unary_factor.cjs](unary_factor.cjs) gives 22 finite local rules, with X as an auxiliary marker for transferring an arbitrarily large left token into the right stack. For example `lllE -> Xrrrc`, `lX -> Xr`, `bX -> E` together implement the source eLarge family; the A-large and A-one-large rules use fixed prefixes of unary runs, preserving their untouched suffix exactly. Ten thousand successive original token steps matched 13,614 unary steps. Bad guards are precisely the relevant forbidden local prefixes on valid token words. Factor saturation widths 6–14 produced abstract bad words and widths 16–20 hit limits; no invariant.

[unary_phase.cjs](unary_phase.cjs) constructs the rational whole A-to-A round relation on this exact encoding. The A pass is a finite streaming parser and the E pass guesses the last left token of size 2 (or that none exists), checks that every subsequently transferred left token has size other than 2, and converts this suffix to right unary tokens. This yields 167 live states (298 before trimming). The source token equations justify the construction, while the implementation was crosschecked on 1,000 authentic whole-phase returns; the new automaton itself has not yet been formalized in Lean. Iterated exact backward preimages of the AOK complement have minimized DFA sizes 16, 64, 350, 1,732, 8,004, 35,906 for horizons 0..5. All exclude the seed; the next subset construction exceeded 150,000 states. No fixed point.

[unary_phase_forward.cjs](unary_phase_forward.cjs) searches for a closed subautomaton of a finite-horizon bad DFA by retaining the exact transitions used by its seed and phase images. Horizons 0..4 did not close. [unary_phase_bimachine.cjs](unary_phase_bimachine.cjs) retains both forward-prefix and reverse-suffix automaton contexts at each character. It constructs the exact product with the phase graph, then reverse-propagates output suffix states from final graph vertices to collect all successor annotations. A stable annotation set excluding all bad finals would prove closure of the unbounded unary language. Horizons 0..3 failed; at horizon 3 (seed only) the first bad admission was round 20 with 7,721 annotations, and the witness was a prepared word, not reachable from the original seed. These are sound finite proof-search interfaces, not decisions. Reproduce in this directory with `node unary_phase.cjs 5 60000 150000 1000`, `node unary_phase_forward.cjs 4 0 100 60000 500000`, and `node unary_phase_bimachine.cjs 3 0 100 60000 500000`.

## Source-accepted two-gateway theorem

[D116A1Gate.lean](D116A1Gate.lean), original-source [run 47725321474](https://github.com/FlareZ123/bb6/actions/runs/47725321474), commit `cf2a9dea58ed1f3cf4c9769bc51cea7540621470`. Define a protective regular language P: left tokens positive; right zero only in 10 with predecessor >=3 or beginning; right 2 only after 1 or at beginning. In A the left head is 1,3 or empty, and a leading right 2 requires left head3. In E the right head is not2, and leading 10 requires left head3. A 7-state left summary and 23-state right summary certify this envelope using finite ordinary kernel checks (no native evaluation axioms). Cap5 is used ONLY to prove conditional preservation, not as a claimed safe quotient. The two exact cut prefixes are A right [4,1,0] and A right [1,0,1,2], with arbitrary tails. [D116A1Cut.lean](D116A1Cut.lean) generalizes the summary interface to different pre/post acceptance conditions. Theorem `preserved` proves P survives every true token step whose input is not a gateway, `progress` guarantees a step in P, and `dead_requires_gateway` proves every reachable dead token configuration implies a reachable gateway. `no_gateway_never` composes a proof of excluding the gateways with original-machine NeverHalts. Both gateways are still open: no unconditional leaf decision or roster decrement.

This reduces first-exit proof search to the two A-to-E events. In particular any real path before its first gateway may be restricted to P. The old capped obstructions do not contradict this conditional result. The source run also compiles D116A1Summary after fixing its scoped-open doc comment.

Additional search tools: [unary_local_pairs.cjs](unary_local_pairs.cjs) uses exact microstep backward regular preimages and reverse suffix subsets, with a least finite pair relation at the marker. Without anchor/context distinctions it admits spurious one-step paths. [unary_local_window.cjs](unary_local_window.cjs) retains 1..8 exact stack-end characters in addition to the preimage summary and still admits abstract paths through horizon10 (no decision). [unary_ice.cjs](unary_ice.cjs) replaces full windows by counterexample-directed prefix tests: the preimage of a required prefix p under aT->cT is a if p is a prefix of c, a followed by the unmatched suffix of p if c is a prefix of p, and empty otherwise. Adding the corresponding intermediate predicates eliminates each particular spurious trace. In 372 iterations the initial left predicate set remained small while the right predicates grew to 896 (without gateways) or 851 (with gateways); neither run closed. This suggests using regular predicates and the new protective envelope, not enumerating more individual exact prefixes.

## Source-accepted unclipped unary certificate interface

[D116A1Unary.lean](D116A1Unary.lean) and [D116A1UnarySummary.lean](D116A1UnarySummary.lean) formalize the 22-rule exact unary encoding and its finite-summary certificate. Original-source [run 47728262978](https://github.com/FlareZ123/bb6/actions/runs/47728262978) passed at commit `583e93981e2e8270686073d49053fbcc25bcacd4`. `step_sim` lifts every exact token step with positive left tokens into a finite unary microstep path. `unary_never` turns any seed-containing rule-closed unary invariant excluding the two gateways into original-machine NeverHalts. `summary_never` instantiates this with two bottom-up finite automata and an allowed relation on their states and the marker. `enc_gate` proves the literal gate prefix conversion. Unlike capped token abstractions, this interface has no bound on token size.

The exact right pushdown CEGAR experiments use a proof-ranked NFA to extract finite counterexample paths, with exact right suffixes and progressively refined left summaries. 62 refinements produced 237 left predicates and 773 controls without closure. The guarded variant uses the proved P envelope, with 21 refinements, 71 left predicates and 3,805 controls; modular summaries also failed to close. Alternating one-stack regular reachability projections oscillated without excluding the gates. The correlated variant retained old pair relations and exact-stack suffix annotations: after five refinements it had 448 left states and 19,259 pairs, and the next right saturation exceeded 1.2m NFA edges. Starting from P produced 36,944 pairs and exceeded 1.45m edges on the sixth saturation. These remain incomplete searches, not claims that no regular invariant exists.

## Prepared gateway counterexamples

The new [D116A1GateObstruction.lean](D116A1GateObstruction.lean) records a short exact first-gateway path and a longer exact second-gateway path. First: A([], [4,1,0]) -> E([], [1,2,1,0]) -> A([1], [1,2,1,0]) -> A([1,2], [1,1,0]), dead in the token semantics. Second: A([1,5,5,7,1,5,8], [1,0,1,2]) is a prepared P configuration and reaches a dead token configuration in 785 exact steps without visiting the first gateway. The proof-carrying exact runner does not clip. The initial CI run compiled the path and obstruction theorem but failed on auxiliary decidability synthesis; corrections and the short witness were committed in `987c7a93bc61adf1e3388fada9564c6a9ac07895`, with original-source [run 47729082412](https://github.com/FlareZ123/bb6/actions/runs/47729082412) now successful (head `54185724610b67097306245860a3f025224909b9`; both gateway obstruction theorems accepted). Neither example is asserted reachable from blank. In particular P cannot simply be strengthened by banning the first gate while admitting all second-gate configurations: a safe proof must distinguish the reachable second-gate cases or exclude them.

A final sensitivity test using the exact token runner checked every single deletion of a non-head left token and every single decrease of such a token to a positive smaller value in the second prepared witness. None reached a guarded dead token state within 2,000 steps while avoiding the first gateway. This is a finite neighborhood observation only, not a proof of global witness minimality.
