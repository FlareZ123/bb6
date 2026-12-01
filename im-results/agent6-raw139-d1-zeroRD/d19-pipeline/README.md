# Raw139 D1=0RD / D0=19: second-level discovery frontier

The D0=19 frontier has eleven candidate-complete E0 branches and four outstanding trajectories. H1142 is reduced by a kernel-checked C0 return map to avoidance of two explicit word patterns; a new exact 22-state synchronous regular relation represents the entire section and enables finite automaton certificate checking. No full D19 parent Cover is accepted. The full D0=19 census (cut 250) had 23,277 unresolved leaf candidates. Its next queried slot is E0 (index 8 in the 12-entry table), unlike D0=10's C1. Partition by the 13 admissible E0 values. Run the existing two-stage strong classifier unchanged, using the pinned core artifact 15260471999 from run 46137436779, with only the child-slot assignment in cert_census.cpp changed from p[5]=child to p[v==2?1:v>=16?8:5]=child; rebuild cert_census and run pipeline/discover.py 19 CHILD OUTPUT for each row below.

| E0 | Candidates | block | ngram | first hole | cycle | open |
|---:|---:|---:|---:|---:|---:|---:|
|0|2303|891|1346|29|37|0|
|2|4561|1469|2886|94|111|1|
|4|932|462|452|13|5|0|
|6|2806|1090|1541|70|93|12|
|8|1199|433|757|6|3|0|
|9|647|212|414|8|13|0|
|10|2002|792|1144|32|34|0|
|16|661|290|364|5|2|0|
|18|1060|438|592|17|13|0|
|20|1916|520|1357|17|22|0|
|21|447|163|269|5|10|0|
|22|3581|1151|2257|94|79|0|
|23|1162|402|726|11|23|0|

Eleven subbranches are candidate-complete. Only E0=2 and E0=6 have unclassified leaves. Replaying the 13 exact tables (holdouts.tsv) for up to 1,000,000 steps using the existing strong.cpp replay routine gives five first-hole arrivals, four translated-cycle witnesses, and four unresolved leaves. The replay routine checks an actual finite trajectory, full translated tail equality and head-window containment rather than accepting a hash collision. To reproduce, compile a wrapper which renames strong.cpp's main and invokes replay(p,1000000) with each table; field t is arrival or cycle entry, s is slot, period, dir and b specify the one-sided translated cycle. The four remaining tables H4043, H1142, H1147, H1155 also survived a separate 100-million-step primitive replay. These are untrusted search outputs until consumed by kernel-checked certificates.

## H1142: exact first-query gate and section dynamics

The partial table `[7,21,11,16,14,8,19,13,6,1,11,24]` is exactly `1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---`, a singleton group in the current 29 November 515/1094 community roster. Its only unspecified action is F1. The other three discovery-open D19 tables are absent by exact literal match in the expanded roster; this is not itself a decision.

[H1142Section.lean](H1142Section.lean) gives an exact, total, positive-cost C0-to-C0-or-F1 section map for every finite pair of binary stacks with implicit zero padding. It works on the original accepted `Z0`, `run0`, and `FAR.fromCodes` objects, including empty-stack boundaries. Write L for the tape strictly left of the head, nearest first, and R for the tape strictly right of the head, nearest first. Let `afterOnes(R)` delete its leading ones and first zero. Then the next section exits at F1 **iff**

* L begins with zero (including the implicit blank) and R begins with 11; or
* L begins with one and afterOnes(R) begins with 111.

Otherwise it returns to C0 in finitely many positive primitive transitions. The exact return map compresses C1 and D1 sweeps, A0/B1/E1 rightward triples, and E0/B1 leftward pairs. The latter pair prepends 01 to the right stack, which proves that a later E1 in the same sweep cannot reach the fatal gate. Blank enters the seed C0 with left stack (including head) [0,1,1], right empty, after exactly two transitions. Therefore all-time avoidance of the two patterns on this single section orbit implies NeverHalts for **all** compatible completions, without any additional hypotheses about finite replay or tape length.

Locally compiled Lean 4.36.0-rc2 with the accepted core artifact 15260471999 (run 46137436779). Source commit [66a5f157](https://github.com/FlareZ123/bb6/commit/66a5f1571e775909e699f2ae34f03e5963f25411), SHA256 `2d8ee060680452d7339a36a9ccf9fd0ec332a8b5c39c6a3231bd86f4e0969f34`. Axiom audit: `fatalGate_exact` [propext]; `section_cert`, `return_iff_safe`, `never_of_safe_gates` [propext, Quot.sound]. No fresh complete source rebuild or nonhalting decision is asserted.

The section source was subsequently rebuilt in run 46297773760 (artifact 15325120271), including the exact first 10,000 safe sections. This is a finite prefix, not a nonhalting certificate.

### Exact regular section relation

[H1142Regular.py](H1142Regular.py) composes seven synchronous finite-word relations (C0 step; D sweep; E pair loop; E exit; A triple loop; A exit; C finish). The alphabet consists of two plain bits and twelve marked state/bit symbols. Each stage replaces the displayed local paired pattern between identical ordinary-bit contexts. The loop exits require the stopping symbols, so the composition models the whole section, not a bounded sweep. Padding a finite tape interval with sufficiently many outer zero cells embeds each finite section on the blank-extended tape. After trimming and minimization the relation has **22 live states and 41 transitions**; exhaustive comparison against an independently implemented primitive interpreter covers 45,057 marked words of lengths 1 through 12, including boundary exits. Reproduce with `python H1142Regular.py --test 12 --json`.

A candidate invariant uses deterministic far-to-near automata for the left and right strict tape halves, with zero-loop initial states and an allowed matrix of summary pairs. Its seed obligation is P(L(11),R(empty)). Its inductivity obligation is emptiness of the product of the section relation, input invariant NFA, and output complement NFA (which also accepts every F1 word). `--certificate FILE.json` checks both, and gives a concrete paired-word counterexample on failure. Every real finite section fits in some padded interval; padding does not change the summaries. Thus an accepted certificate, together with the stage derivation, implies all-time safety. The Python checker is a discovery aid; the formal source bridge and finite certificate theorem below now provide the kernel acceptance route. No H1142 invariant certificate has yet been found.

Exploratory SMT: two-sided zero-loop DFA sizes 4, 5, 6 and 8 per side were UNSAT under the exact relation encoding; a CEGIS instance at 10 per side also reached UNSAT. At 12 and 16 per side CEGIS reached timeouts (unknown). These solver observations are not formal impossibility certificates and should not be treated as general nonregularity. Separate k-gram widening and independent side abstractions likewise failed. The next meaningful task is a stronger invariant or an independently kernel-checked certificate, not further bounded simulation.

Next: derive an inductive word-language or arithmetic invariant for the exact H1142 section map. Consume existing external decisions for the other exact tables if available. Certify translated cycles and last-hole arrivals with the existing D1DirectTraceCycle machinery, then construct child DAGs with exact coverage. No global Canonical37 decrement is claimed.


### Kernel-checked regular-language nonhalting criterion

Locally compiled Lean 4.36.0-rc2 modules using source-rebuilt H1142Section dependency artifact 15325120271:

* [H1142RegularBridge.lean](H1142RegularBridge.lean), commit 723320ffe36cafe396f2710ddbbb5e326870f753: `section_regular` proves every real C0 section belongs to the seven-stage word relation after suitable zero padding. `never_of_regular_invariant` derives nonhalting for all compatible completions from a padding-invariant, seed-containing, safe and section-closed language.
* [H1142RegularAutomata.lean](H1142RegularAutomata.lean), commit 1974f69c186b300a98f2010d7fa29aac30e4aa10: `sectionDFA_sound` proves inclusion in the 22-state DFA using seven stage proofs and a 60-row checked product simulation. The DFA numbering, edges and final state match Python exactly. The reverse inclusion has not been formalized.
* [H1142RegularCertificate.lean](H1142RegularCertificate.lean), commit 5bcbb43515bdf2b6b21b68f904e66cddea8a73bf: `never_of_dfa_certificate` checks a finite product graph of section and word-language DFAs, automatically enforcing C0 safety. Seed, initial zero loop, trailing zero finality preservation and finite closure are the explicit premises.
* [H1142EmitCertificate.py](H1142EmitCertificate.py), commit bf86b6106a5ffa8a9d5893dc793334c474216bd8: emits the complete Lean proof module from a sparse whole-word DFA or two-sided matrix. The all-C0 language negative control returns a bad transition; an empty-language control compiled the emitted graph and padding obligations, but cannot establish the seed obligation.

Axioms: bridge theorems [propext, Quot.sound]; DFA soundness and finite certificate theorem [propext, Classical.choice, Quot.sound]. No sorryAx or native-decide trust extension. Compile in order H1142RegularBridge, H1142RegularAutomata, H1142RegularCertificate, then the emitted module with the original H1142Section .olean directory and new module directory on LEAN_PATH. Run `python H1142EmitCertificate.py invariant.json H1142Candidate.lean` to generate candidate proof source. No accepted H1142 invariant is asserted.

### Exact one-sided right-driver excursions and event reduction

The authentic seed after 51,622 moves and left-stock script reduce H1142 nonhalting to survival of the one-sided right driver. The new checked source is stronger than a bounded trajectory: it describes arbitrary untouched tails and unbounded sweep lengths.

* [H1142TurnCaps.lean](H1142TurnCaps.lean), source-accepted [46337529517](https://github.com/FlareZ123/bb6/actions/runs/46337529517), packages six phase entry/exit caps and 29 arbitrary-tail turnaround rules. A single theorem `excursion_of_cap` proves every compatible combination and every number of sweep blocks with exact cost `s + 18*(k+n) + c + 84*(n+1) + f`. This covers many but not all authentic excursions.
* [H1142FrameGrammar.lean](H1142FrameGrammar.lean), source-accepted [46335331581](https://github.com/FlareZ123/bb6/actions/runs/46335331581) at source 1a1d69558fef073dee1393828753ed3cdc40fff6, compiled artifact 15340626863 (SHA-256 7a9e69678335b8a86322fb51e8a51d081dd867aeee5de0764c6b00fb66293320), proves arbitrary-token-stream processing: from C with strict left `01 L` and right `0000 R`, each token `1^n010101` or `1^n011010` is consumed and `0^n001011` pushed after `01`, respectively in 18+n or 14+n driver steps. The stream theorem allows arbitrary independently chosen token lengths and types. Entry/exit caps connect this to the six-bit forward frame. Complementary `popAlternating` consumes `(10)^n110` in 11+10n steps. These are conditional exact rewrites, not a complete invariant.
* [h1142-event-caps.json](h1142-event-caps.json) records 20 phase-independent C0-to-C0 rewrites and 67 exact-left boundary caps extracted from 3,000,000 driver moves; [H1142EventCaps.lean](H1142EventCaps.lean) is the proof-carrying bank and positive-event survival criterion, source gate [46337894370](https://github.com/FlareZ123/bb6/actions/runs/46337894370) pending. No unobserved event is assumed covered.

The event representation makes regular safety search substantially smaller than the primitive driver. [H1142EventCEGAR.js](H1142EventCEGAR.js) saturates a backward right-stack NFA for exact event caps with an adaptive left-stack DFA. Counterexample reconstruction distinguishes actual vs abstract left tails; it refines the DFA by adding distinguishing substrings rather than increasing every prefix uniformly. The [checkpoint](h1142-event-cegar-checkpoint.json) contains the first 35 refinements; no invariant yet. Independent experiments with correlated two-sided near-prefix pairs plus side-local factors (width 9), position-parity factors (width 10), and a defect-gap-history automaton all admit spurious transitions. The 13-deep exact backward cylinder decision diagram grows to 139,437 live nodes without convergence. These failures are not machine verdicts or impossibility theorems.

The decisive remaining step is an all-time invariant for the exact event driver, or a stronger boundary-to-boundary grammar. The first phase-12 excursion already lies outside the 29 aligned turnaround families, so neither source-accepted macro family alone proves survival. Do not extrapolate the observed alternating prefix or sparse-defect pattern to all future time.

### Exact D19 child proof transport

E0=21 passed full source certification in run [46270132773](https://github.com/FlareZ123/bb6/actions/runs/46270132773), artifact 15314397246. The D19 workflow's lost core download was restored in 553e91d25a026dbbf15fa98dbd28f64fb090f049. E0=9 and E0=16 have source gates [46309768805](https://github.com/FlareZ123/bb6/actions/runs/46309768805) and [46309773742](https://github.com/FlareZ123/bb6/actions/runs/46309773742); both completed proof DAG generation and entered kernel checking. Exact 79/78/77 frontier join modules and CI gate are prepared in 563f04f442386a141bf6956ff5fd6fb62d0c6bd0. The strongest accepted local interface is now 75 obligations at B≥40000 (run 46325578652; see [parent dossier](../README.md)); this consumes E0=4 and E0=18 in addition to E0=21,9,16. E0=23 source gate 46337179418 is queued, not accepted. No D19 parent Cover or global Canonical37 decrement is asserted.


### December 1: exact spatial/temporal reduction of H1142 (agent6)

**Status: unresolved, no Cover, no frontier decrement.** The strongest new target is [H1142TemporalTarget.lean](H1142TemporalTarget.lean). It proves `NeverHalts m` for compatible completions of the H1142 partial machine, conditional on (1) the previously established authentic 51,622-step seed reachability (the extensional equality supplied by `originalSeed_reached` in H1142RightSeed), and (2) a language L of finite state-pair scripts satisfying
```
BlankClosed L := ∀ near, L near → ∃ far c v, L far ∧ RCellPlan false near far c v
∀ n, L (blankPre ++ scriptRep blankLoop n)
```
The fixed words blankPre and blankLoop are generated by [gen_h1142_temporal_prefix.js](gen_h1142_temporal_prefix.js). Here blankPre is the fixed 940-pair, 11-round transient, and blankLoop is the 51-pair word
```
CCCDDDEDDBCCACDECDDCDEADEDDBCCCDDDEDDBCCEBECBCEBCCDEBCBCEBEDDBCCBDDBCCEBBEACACDEDCACDEDCACDEBCEBDBCCEB
```
The generator produces 42 independently kernel-checkable modules covering all 167 initially represented right cells, and H1142TemporalJoined.lean. **All 42 modules and the joined theorem `seed_temporal_prefix` passed Lean 4.36.0-rc2 locally.** These are proofs of local consistency for arbitrary repetition count, not a conjecture from the finite orbit. The generator output's transient is 11 rounds, its periodic plan is one round. The generator's remote git blob is e57c2e9b3d1373ab9338462bcbb6e3f27df2580e. Compile with the existing source closure and LEAN_PATH, then:
```sh
node gen_h1142_temporal_prefix.js .
for j in $(seq 0 4 164); do lean -o H1142TemporalGroup$j.olean H1142TemporalGroup$j.lean || exit 1; done
lean -o H1142TemporalJoined.olean H1142TemporalJoined.lean
lean -o H1142TemporalBridge.olean H1142TemporalBridge.lean
lean -o H1142TemporalTarget.olean H1142TemporalTarget.lean
```
Compile dependencies H1142RightCrossing, H1142CoreRound, H1142ParametricScripts, H1142PartialCrossing, H1142TemporalLanguage, H1142TemporalSource, H1142TemporalRows first. Large single-file string-decoded witnesses exceeded local RAM; generated groups use literal pairs and kernel reflection, no native_decide.

* [H1142RightCrossing.lean](H1142RightCrossing.lean): repaired empty-output error using monotone represented tape length; exact endpoint interleave.
* [H1142CoreRound.lean](H1142CoreRound.lean): arbitrary left stock and arbitrary number of right alternating 6-cell blocks removed from a full round. One core script remains; `core_round` preserves exact source endpoint and adds six left cells.
* [H1142ParametricScripts.lean](H1142ParametricScripts.lean) and [generator](gen_h1142_parametric.js): six exact parametric blank-extension and defect transformations, including two independent unbounded runs. These are individual rules, not an inductive orbit grammar.
* [H1142RightSummary.lean](H1142RightSummary.lean): dual reverse-right-DFA abstraction with per-phase return overapproximation, safety and exact cross-phase transfer. Sound even for divergent calls.
* [H1142PartialCrossing.lean](H1142PartialCrossing.lean): spatial coinduction; each consistent cell either services the requested script or provides one more guaranteed primitive step. Thus no strictly decreasing word-size or termination hypothesis is needed.
* [H1142TemporalLanguage.lean](H1142TemporalLanguage.lean): prefix-closed DFA inclusion checker using reachable subsets of far DFA states and cell bits, with explicit local macro witnesses. This is a finite certificate interface for BlankClosed, not a particular successful DFA.
* [H1142TemporalSource.lean](H1142TemporalSource.lean), [H1142TemporalRows.lean](H1142TemporalRows.lean), [H1142TemporalBridge.lean](H1142TemporalBridge.lean): exact temporal interleaving, finite transient/periodic row checker, and source NeverHalts bridge via extensional padding. All above new theorem modules checked locally (no sorryAx; standard axioms only). Not an independent full CI source closure gate.

Failed search evidence: a defect-gap overapproximation admits actual F1 counterexamples; weighted global reverse-DFA CEGAR improved minimum abstract counterexample cost from 2 to 180 primitive moves at 2,000 states but did not close; phase-local DFA transfer product is expensive and still spurious. In temporal direction, exact one-blank-cell preimages of the universal language have minimal DFA sizes 3,5,9,25,57,89,185,377,761,1529 (depths 1--10), no stabilization. Sample k-gram temporal languages up to order 25 fail one-cell inclusion. Finite prefix trie at 12 simulated rounds (360,879 states) passes closure only for those finite histories; adding inferred periodic cycles at 16 rounds (563,347 states) fails inclusion. Neither failure proves the desired language nonexistent. A sample of 30 rounds shows the first 339 columns repeat an exact six-column script pattern over the last five rounds; this is only an observation beyond the formally certified 167-cell prefix. **Do not rerun merely to reproduce those failures.** Pursue structured temporal languages with parametric block repetition or a new transducer synthesis algorithm; the initial nonblank seed and left side have been discharged as separate conditional interfaces.

The locally checked `never_of_temporal_target_from_padded` (d1d33b163de31106c2dfc56a9d5e75739f11443b) accepts the definitional interface of `originalSeed_reached` directly; this removes the remaining seed conversion glue without rerunning the packed trace. [h1142_temporal_search.py](h1142_temporal_search.py) preserves the untrusted exact preimage and k-gram inclusion experiments. A concrete closure certificate remains necessary.
