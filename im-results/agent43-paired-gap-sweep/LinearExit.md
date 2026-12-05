# Exact linear exits, opaque suffixes and separator-rank reentry

**Status.** The linear grammar and one-separator carry are kernel-checked against the original literal runner in [CI 47319819861](https://github.com/FlareZ123/bb6/actions/runs/47319819861), pinned to `f710e510c2d84eda75132ca70c1d16eff9ddc052`. The two new modules below compile under Lean 4.36.0-rc2 with exact relevant definitions/proofs copied from that source into a reduced local dependency harness. Full original-source closure is confirmed by [CI 47413147339](https://github.com/FlareZ123/bb6/actions/runs/47413147339) (audited both root `_exit` declarations). The subsequent modules and exact remaining obligations are described below. No new blank-root decision or weighted Cover is claimed.

The target is the Raw10 pilot H262/H171 and H260/H465/H280, with H289 treated as a downstream companion according to the 15:06 Critic routing. The outstanding quantified obligation is `ResetClosed` in [ResetReduction.lean](ResetReduction.lean), or another invariant restricted to authentic section configurations. **Both the unrestricted RD SectionLanguage and ResetClosed strategies are formally refuted by a prepared-halt witness (below).** Arbitrary-length return proofs must be composed on authentic section configurations before consuming any literal.

## Exact right exits, including opaque suffix

Notation and literal semantics: [BoundaryCarry.md](BoundaryCarry.md). Write X=01, J=10101, K=01011 (nearest-first). For right exits from B on the entire regular language (X|J)*(epsilon|101), the exact output is obtained recursively:
- epsilon -> X, cost 3;
- terminal 101 -> K, cost 19;
- Xw -> X u, cost n+4, if w -> u cost n;
- Jw -> K u, cost n+20, if w -> u cost n.

All returns have state C. For Xw, B0 and C1 move left and leave the right continuation 01. The inner exit on w returns C with u; C0,A1 then prepend X to u. For Jw, the five left moves B1,D0,E1,F0,C1 leave the right continuation 00110. After the inner C return, the five right exits on that continuation cost 1,1,3,3,7 and prepend K to u, independently of u. This proves the formulas by grammar induction, not finite-word extrapolation. For example B on X^a 1 X^b, b>=1, returns C with X^(a+2)1X^(b-1) at cost 4(a+b)+15. C on 1w returns A with 1u at cost n+2. The prior terminal-separator theorem applies when b=0.

**New: [PairedGapProtected.lean](PairedGapProtected.lean).** Replace the terminal bases by 00W and 10100W for *any* opaque suffix W. Their exact outputs are XW and KW, with costs 3 and 19; the same X and J induction composes over arbitrary many separators. Every transition is a primitive-run equality uniformly in the untouched opposite tail and the arbitrary W, not an observational equivalence. Additional exact local rules B(11W) -> B(10W) in 3 steps and B(100W) -> A(101W) for RA / B(101W) for RD in 5 steps supply the essential zero-defect repair boundaries. No corresponding LB rule is assumed.

## New three-state parser and exact reentry rank

[PairedGapReentry.lean](PairedGapReentry.lean) treats an output tape O in (X|K)* as a *whole* token word. Its greedy reentry parser has pending strings epsilon, 1, 101. The table shows emitted input tokens and new pending string.

| Pending | Read X | Read K |
| --- | --- | --- |
| epsilon | X; epsilon | XX; 1 |
| 1 | epsilon; 101 | J; 1 |
| 101 | J; epsilon | JX; 1 |

Every row is an exact word identity. On exhaustion, append the pending string as terminal epsilon, 1 or 101. Thus the parser constructs a code in (X|J)*(epsilon|1|101) with exactly the original bit word. Each K contributes one separator, and pending 1 or 101 accounts for one separator. For any input list O and initial pending p, the number of emitted J plus the final pending indicator equals #K(O)+[p nonempty]. This is proved by induction over the token list. In particular with initially empty pending:

- If O ends X, the parser ends epsilon or 101, so the existing linear exit theorem gives an unconditional second B exit into C with its exact primitive count for every such O. No nonlinear recursion is required.
- If O ends K, the parser ends 1, and its number of J is exactly #K(O)-1. This is a strict rank decrease relative to the output separator count, even when the tape grows. It supplies a well-founded induction parameter for terminal reentry.
- The parser also takes a nonempty pending p; this is useful for the leading-double case rather than rederiving its word decomposition.

The local theorem `parseOutput_input` is axiom-free; the rank and exact exit results use at most propext and Quot.sound. All proof code is in the two modules and audit root [PairedGapReentryAudit.lean](PairedGapReentryAudit.lean).

**Important limitation:** the rank identity does not yet bound the separator count of *arbitrary nonlinear terminal carry outputs*, and is not by itself a termination proof for all terminal codes. Nonlinear C returns can have internal zero defects; the naive hypothesis that every such output is an ordinary (X|K)* tape is false. For example, LB B-exit on tokens J J X J X J X X X J X X X followed by 1 takes 30675 moves, returns C, and starts 0101001010. RD also has examples. These are exact macro computations (not authenticated blank paths); the protected suffix theorem is a means to handle such defects without pretending they vanish. The candidate full section language V is not contradicted by this prepared exit. Its all-time closure remains unproved.

## Exact left sweep transducer

For an ordinary section B0 with left word beginning 1 and ending 1, no 00, 111 or 11011, tokenize the word as initial 1 or 11 followed by X=01 or Y=011, where successive double separators have at least one intervening X. Consume the current blank and initial 1 to enter B with right word 01; with initial 11 enter D with right word 001. Each legal forward transition below prepends its output word to the right half:

| State | token | next | output | moves |
|---|---|---|---|---:|
| B | X | B | 01 | 2 |
| B | Y | D | 001 | 3 |
| D | X | F | 11 | 2 |
| F | X | B | 00 | 2 |
| F | Y | D | 000 | 3 |

D on Y is excluded by the grammar. A guarded exceptional prefix 10010101 (eight input cells) plus the current blank has a fixed 21-step left-exit entry to B with right word 001100011001. **Correction for the seam:** if the consumed prefix's final 1 is the first of a double, consume the extra 1 via B1 (one move), prepending 0 and entering D. This is necessary, for example on 100101011. Subsequent token transitions are identical. Thus the left phase is completely classified for the candidate V language (including its exceptional prefix). This leaves a reversed five-edge graph for the right phase, with right input blocks 01, 00, 001, 11, 000, then one of the initial-prefix output words. Rightward initialization consumes the blank in state B,D,F. No E0 dependency in the left transducer.

The linear and protected exits plus rank parser are suitable for a proof over the reversed graph. The unresolved subproblem is a ranked output contract for the terminal grammar (X|J)*1 with multiple separators, including zero-defect branches. Prefix-only saturation overapproximates dependencies and produces spurious terminal paths. Do not treat those as actual halting runs. Aim for a correlated grammar or a well-founded carry contract, not another longer bounded replay.


## Arbitrary-rank carry algebra (2026-12-04)

The development no longer requires separately expanding each finite alternating length or number of nonterminal separators.

* [PairedGapOneCarry.lean](PairedGapOneCarry.lean), [CI 47414463991](https://github.com/FlareZ123/bb6/actions/runs/47414463991), proves a counted right exit for every terminal word X^a J X^b 1, all a,b >= 0 and all three variants. The output is one of A/B on 1 X^l 1 X^r, B on 1001 X^m, or C on X^m. The proof is closure of these four shapes under an arbitrary X wrapper, not bounded enumeration. The sole short J-over-A case uses exact variant-specific primitive runs of 149/193/175 steps. The Scan interface is uniformly quantified over the untouched right exterior.
* [PairedGapDrift.lean](PairedGapDrift.lean), [CI 47415444282](https://github.com/FlareZ123/bb6/actions/runs/47415444282), proves the exact separated-word law for arbitrarily many separators. Define S(a;g;b) = X^a 1 X^(g[0]+2) 1 ... X^(g[last]+2) 1 X^b, where the middle list g can be empty, and G(a;g;b)=1 S(a;g;b). Then B(S(a;g;b+1)) exits C with S(a+2;g;b) in 4a+19+4b+sum_i(20+4g[i]) primitive steps. All internal gaps are invariant. The X wrapper on A sends G(a;g;b) to B,G(a+1;g;b); on B it sends G(a;g;b+2) to A,G(a+5;g;b). Thus XX on A shifts first gap by six and reduces last gap by two, indefinitely while reserve remains. The J continuation 00110 sends A,G(a+2;g;b+2) to A,G(6;a::g;b), and B,G(a;g;b+2) to B,G(0;(a+4)::g;b).
* [PairedGapReserve.lean](PairedGapReserve.lean), [CI 47417041490](https://github.com/FlareZ123/bb6/actions/runs/47417041490), combines these laws into a deterministic arbitrary-rank terminal-code evaluator. Each outer X wrapper consumes 0 units of last-gap reserve in state A and 2 in B, toggling A/B; each J wrapper consumes 2 and preserves A/B. The exact recursive reserve is a sufficient (not necessary) bound; with adequate reserve, all outer wrappers exit and every resulting gap is explicitly computed. The first J above X^b 1 gives G(6;[];m-2) in A for carry state A,m>=2, or G(0;[];m+4) in B for carry state B. This is stronger than the coarse 2*number-of-wrappers bound.
* [PairedGapBarrier.lean](PairedGapBarrier.lean), [CI 47418082974](https://github.com/FlareZ123/bb6/actions/runs/47418082974), proves the same separator law when the analyzed segment terminates at 00 followed by an entirely arbitrary opaque suffix W, at exactly the same cost. B on G(a;g;b+2)0000W scanning X exits A with G(a+5;g;b)W: two protected exits eliminate the four barrier cells without processing W. This is useful for actual mixed-zero reentries, where assuming all outputs have only 11 defects is false.

**The reserve test does not solve the authentic orbit.** In an exact macro trace of the RA seed A (not a Lean-certified blank computation), after collapsing regular epochs the first three boundary inputs had lengths 16,31,41; the third had one terminal call with one J, two wrappers from that J through the outermost prefix, and last-run length 28, which satisfies the coarse reserve test. The next boundary input length 401 already had five nonlinear terminal calls (including 6 crossings and 153 outer-prefix tokens including the first J, last-run length 16). Thus an argument based solely on a uniformly long last gap would not cover the authentic path. This observation is a prioritization clue, not an accepted decision.

## Exact correlated graph reduction

[PairedGapGraph.lean](PairedGapGraph.lean) ([CI 47417541114](https://github.com/FlareZ123/bb6/actions/runs/47417541114)) proves the entire left transducer including the exceptional prefix and seam, then reduces both authentic blank seeds (and each mirrored literal) to a RightGraph witness. No probabilistic inference and no bound on path length is used. SectionLanguage is the exact inductive grammar of four initial prefixes followed by the legal five-edge path. The right invariant P(q,p,U) must preserve correlation between the *left* graph vertex q, the current right state p, and complete nearest-first tape U. This is essential: a union of uncorrelated local prefix classes is insufficient.

[PairedGapCore.lean](PairedGapCore.lean) ([CI 47418009190](https://github.com/FlareZ123/bb6/actions/runs/47418009190)) removes all special finish obligations. Every initial prefix's output is itself a legal reversed path from its entry vertex back to B:

| prefix | reversed right blocks |
| --- | --- |
| single | 01 |
| double | 001 |
| special | 00,11,000,11,001 |
| specialDouble | 000,11,000,11,001 |

A RightCore witness therefore requires only the three initial exits (B -> C,01; D -> C,01 for RA / C,010101 for LB / A,01 for RD; F -> B,11), the five correlated reverse edge transfers, and one normalization at graph vertex B. The theorem core_six_seed_defined then yields defined ordinary runs of every length from both genuine blank starts. **This is conditional on constructing the witness, not a proof of nonhalting or a weighted Cover.**

[PairedGapGraphEdges.lean](PairedGapGraphEdges.lean) ([CI 47417453618](https://github.com/FlareZ123/bb6/actions/runs/47417453618)) discharges the normal long-tail cases for all five reverse blocks over arbitrary g. In particular C-X,C-00,C-001 hold for any U; B-11 on a leading double gives exactly 1001U; B-001 and B-000 on that zero form repair it using a protected exit, no tail read. The other transfers are direct compositions of the exact drift law (A/B/C separated shapes with the required leading gap and final reserve). See theorem names edge_A_00, edge_A_001, edge_A_000, edge_A_11, edge_B_00, edge_B_001, edge_B_000, edge_C_11, edge_C_000, zero_B_001, zero_B_000. These give the useful unbounded part of the five edge contracts.

### Earlier graph proof obligation and its limitation

The original plan was to construct RightCore.P for each selected variant. For RD this is not possible if the old SectionLanguage and full graph-start obligations are retained; see the prepared counterexample below. The following local constraints remain useful for a narrower authentic-orbit invariant. At B, ordinary normalized forms must be A with G(a>=2;g;b) or 1X^m, B with G or 1X^m or the guarded leading 1001 form, C with S(a>=2;g;b) or X^m. At F, the B form observed is leading double; keep the vertex index to avoid permitting B-11 on a generic singleton and generating spurious multiple zeros. At D keep the exceptional zero-repair branch and the RD A,01 seed. The source [PairedGapNormalize.lean](PairedGapNormalize.lean) supplies normalization lemmas for the listed ordinary/guarded forms (full-source [CI 47418798983](https://github.com/FlareZ123/bb6/actions/runs/47418798983)), and [PairedGapShortRank.lean](PairedGapShortRank.lean) supplies the strictly lower crossing rank at a short B0 or C1 reentry (full-source [CI 47418817070](https://github.com/FlareZ123/bb6/actions/runs/47418817070)). On terminal b=0, B0 of G(a;g;0) is S(a+1;g;0), a terminal code of exactly len(g) J tokens, strictly smaller than the len(g)+1 separators in G. On b=1, B0 is counted and leaves C on S(a+3;g;0), again of lower crossing rank. Do not equate this local rank decrement with the missing full result contract for nonlinear returned zero-defect words. Continue on that contract only for a restricted authentic-orbit language, not the unrestricted RD graph. No new selected literal has been consumed in Canonical37.

**Why the leading-gap guard is necessary:** in [PairedGapGuards.lean](PairedGapGuards.lean), C on prepared left 011U scanning 000R hits undefined F1 in 8 steps, while A on 1011U scanning 00R hits F1 in 7. Both are literal, exterior-tail-uniform equalities (full-source [CI 47419097651](https://github.com/FlareZ123/bb6/actions/runs/47419097651), both equalities axiom-free). The first two right moves of the former produce B on 11011U with current 0; B0,C1,B1,D0,E1 then reach F1. Thus relaxing the first-gap guard really admits halting configurations, not merely a counterexample to a convenient output type. Neither prepared configuration is asserted reachable from an authentic blank seed. This concretely explains why the graph witness must exclude such short-head C/A words at their corresponding edges.

## Protected carries, signed repair and the RD obstruction

[PairedGapCarryPad.lean](PairedGapCarryPad.lean) (source commit dbf79fc, [CI 47444066153](https://github.com/FlareZ123/bb6/actions/runs/47444066153)) lifts the entire alternating terminal carry to an arbitrary opaque suffix: B on X^k 1 0^pad T returns A or B with 1 X^m T at the same exact cost as on blank extension. The pad is 2 initially for RA/RD and 6 for LB, increases by 4 precisely on the B branch, and satisfies pad+2k=2m. This is an unbounded checked equality, not just a finite barrier probe.

[PairedGapNegativeRepair.lean](PairedGapNegativeRepair.lean) (348b7e7, [CI 47446022451](https://github.com/FlareZ123/bb6/actions/runs/47446022451)) proves a complete B0 return on 11 gaps(gs) X^(a+3) 0 X^(b+1) T, with exact cost leftCost(gs)+rightCost(gs)+4a+33. The output is 11 gap(1) gaps(gs) gap(a) X^b T, where gap(i)=X^(i+2)1. The suffix T is untouched. A single-led variant has cost 4a+9. The general signed_repair theorem inducts over any finite list of positive/negative markers with the required one-X reserves; every negative becomes positive and contributes one extra index-1 gap at the front. This applies to every E0 variant and uses no E0 transition. It does not assert that all outputs of the boundary mechanism have adequate separation for repair.

**RD obstruction.** [RDPreparedCounterexample.lean](RDPreparedCounterexample.lean) (corrected source 5e2e77d, [successful CI 47449207587](https://github.com/FlareZ123/bb6/actions/runs/47449207587)) contains a deterministic primitive trace certificate: the prepared nearest-first left tape
```
1101011010110101010101010110101101011010101101011010101011010110101101010110101011
```
at B0 with blank right is admitted by SectionLanguage, but the RD machine reaches undefined F1 after 782130 ordinary moves. The certificate uses [PairedGapPacked.lean](PairedGapPacked.lean) for a packed integer simulation commuting with the literal runner, then 191 bounded blocks of length at most 4096 and a balanced composition. The packed runner bridge and a sample block were locally checked in an extracted Lean 4.36.0-rc2 dependency harness; full original-source audit succeeded after arithmetic-indexed joins eliminated excessive definitional unfolding (the earlier audit 47446769831 failed on recursion depth). The checked theorem rd_core_impossible negates the existence of the old RD RightCore, since that core would imply arbitrarily long defined runs from *every* section admitted by the grammar. The same witness is sectionCfg [0,0,5,0,0,1,0,2,0,0,1,1] 0; checked rd_reset_impossible refutes the older unrestricted ResetClosed as well. This is a counterexample to the universal prepared-section claim, NOT a halt from a blank seed. Do not spend further effort constructing that unrestricted witness for RD.

## Compressed authentic-orbit research

[segment_orbit.py](segment_orbit.py) (a49150d) implements exact-integer exploratory macro evaluation of both blank-derived seeds, with repeated separator patterns stored as (pattern,multiplicity). Long alternating and J-X blocks are processed with affine gap updates and quadratic counted costs, regular epochs with their checked closed formula, and short cases by recursive macro reentry. Small primitive and uncompressed macro cross-checks were successful in the local development harness. Reproduce with `python3 segment_orbit.py --check` and `python3 segment_orbit.py --variant RD --seed 1 --epochs 126 --wall 0`. These counts are computational evidence, not Lean blank-root proofs. In the local development evaluator the RD mirror seed (seed 1, corresponding to H465) advanced through 126 macro-level sections to ordinary time 26018622520535725531601626801193600424380954409997690412419056409840584412571325259601139282184497434, represented by 541 compressed blocks. All 126 recorded RD mirror sections had no internal negative marker and ordinary inter-marker gaps at least three. This suggests pursuing a stronger, authentic-seed-specific invariant and periodic pattern induction. Neither an arbitrary strict grammar nor a finite astronomical trace establishes nonhalting. No new weighted Cover or Canonical37 consumption is claimed.

### Exact counted compression of arbitrary periodic crossing motifs

[PairedGapPeriodic.lean](PairedGapPeriodic.lean) (27b6173, [CI 47448896694](https://github.com/FlareZ123/bb6/actions/runs/47448896694)) retains primitive time in ScanN. A doubled J-X block on A first gap 5 or B first gap 7 restores that head/state, inserts offset pair [11,3] or [3,11], and consumes 6 X's of reserve. For k doubled blocks the scan cost is k*(504+6*sepCost(gs,b))+720*tri(k); the original middle list is unchanged. The step count excludes the outer initial left launch, which is covered by the full wrap theorem below.

[PairedGapAffine.lean](PairedGapAffine.lean) (85323eb, [CI 47449708095](https://github.com/FlareZ123/bb6/actions/runs/47449708095)) generalizes this to any finite sequence of alternate/cross tokens. Compile a plan consisting of end phase/head, inserted interior, reserve d, and affine cost c*S(gs,b)+z. Composition adds reserves, prepends new interior lists, and adjusts cost for the right plan's reserve and left plan's inserted weight. A stable plan repeated k times has cost k*(c*S+z)+c*(4d+weight(inserted))*tri(k), with no dependence on materialized repetitions. [PairedGapStable.lean](PairedGapStable.lean) (cd6b598, [CI 47450185851](https://github.com/FlareZ123/bb6/actions/runs/47450185851)) proves that every motif containing a cross forgets its initial head gap; the phase is an involution. Hence one doubled motif is enough warm-up, and all later doubled repetitions have stable head/state. This justifies general bulk compression under the exact reserve guard instead of guessing periodic stability.

[PairedGapWrap.lean](PairedGapWrap.lean) (835799c, [CI 47450411251](https://github.com/FlareZ123/bb6/actions/runs/47450411251) , accepted) lifts the counted scans to complete RightExit proofs by counting all initial left moves and composing with the inner exit. It also proves closed carry formulas at even and odd indices, and 2*tri(k)+k=k*k. This provides a compact certificate interface for long-reserve blocks in the astronomically large exploratory orbit. It does not handle exhaustion of the reserve by itself.

### LB-specific mixed-zero reduction

[PairedGapLB.lean](PairedGapLB.lean) (1964753, [CI 47449898279](https://github.com/FlareZ123/bb6/actions/runs/47449898279)) proves B on 100W in the LB variant takes three left moves to B on W with right continuation 110. Any counted inner exit followed by that continuation yields a full counted exit. For W=X^b the output is A,1X^(b+3), cost 8b+17; for W=S(a;gs;b+2), output A,G(a+5;gs;b), cost 8a+19+2*S_cost(gs,b). The compressed simulator now uses this exact recursive reduction instead of a primitive finite-tape fallback. Local mixed-word primitive regression: 500/500 exact matches. The local evaluator reached 100 macro-level sections for both LB seeds; ordinary times were 4002903135748126361789014068471320588093919027915790447764356489616516 (mirror, seed 1) and 11120554385542900688251345489210524753184991633934064138738316322323493502 (original, seed 2). These are computational observations, not verified blank-root decisions. H280 remains a selected unresolved literal.

### Remaining mathematical task

Replace unrestricted SectionLanguage/ResetClosed by a genuine orbit-specific invariant (or another decision method). The exact affine block proofs now remove the cost of astronomical long-reserve runs. Remaining short-reserve recursive contracts must exclude F1 on actual seeds. A naive all-positive minimum-gap-3 grammar is not closed under a single boundary step: random prepared strict sections can create leading negatives or gap-2 defects, and signed repair needs its actual separation guard. Thus neither a minimum-gap heuristic nor a long finite trace can be presented as a proof. No new selected literal consumed; Canonical37 remains conditional.

## Universal rank termination (all three variants)

[RankExit.md](RankExit.md) and [PairedGapRank.lean](PairedGapRank.lean) (0c4822b, [successful CI 47451950439](https://github.com/FlareZ123/bb6/actions/runs/47451950439)) give the new unconditional theorem `rankExit_all`. Greedily delete initial X=01 pairs and count all other single bits; call the result d(W). For every finite W, either there is a uniform finite halt or a uniform exact right exit into A/B on 1U or C on XU, with output rank <= d(W). Strong induction on rank then length closes every recursive call, including short reserves and mixed defects. No bounds on word size or defect count; no assumption of authentic section membership. The earlier conditional RightCore and ResetClosed goals are NOT needed for this termination theorem. They are false for RD. Nonhalting still requires excluding the halt outcome for actual starts and returns.

[PairedGapRankScan.lean](PairedGapRankScan.lean) (db8922f, CI 47452110910 dispatched) extends to arbitrary finite right-prefix scan and complete B launch + scan. Output rank <= d(W)+length(P). Local Lean harness passes, independent full closure pending at this checkpoint. The future target is a narrower reachable orbit invariant or right-frontier map analysis, not proving an unrestricted prepared-word return theorem without a halt branch.
