# Raw139 normalized D1=0RD (agent6)

New depth-0 row (0, code 13): [7,24,11,24,14,24,24,13,24,24,24,24], ordinary code 4*destination+2*write+right, unknown 24. Not yet a closed row or global roster removal.

**Lean**: D1ZeroRD.lean compiled locally with Lean 4.36.0-rc2 against the accepted normalized artifact 15093190882. exactTable and rowMember link to Raw139Normalized; cover uses the real first-hole TNF theorem, 11 checked side cycles, and the weighted halt branch at t=5 (bound 11). Remaining D0 codes 2,6,8,9,10,16,17,18,19. Axioms: propext, Classical.choice, Quot.sound. No fresh dependency rebuild claimed.

## Candidate census, cutoff 250

| D0 | Leaves | Unclassified |
|---|---:|---:|
|2|3083389|19211|
|6|2521662|7244|
|8|1476367|7371|
|9|1115867|3863|
|10|2440873|24267|
|16|3754820|36142|
|17|3266852|29336|
|18|8031302|56348|
|19|5898765|23277|

All partition identities checked by arity-aware counts. Prefix-sharing census with exact translated cycles, small FAR, state graph closure and last-hole leaves; untrusted discovery, not Lean proof. Compressed sources reconstruct with Python standard library: lzma.decompress(base64.b64decode(Path(...).read_text())). Compile g++ -O3 -std=c++17. Run d1 D0 250, which writes /tmp/d1-0rd-d0-D0-cap250.txt. Run strong input 1 then run stage 2 on stage-1 open lines converted to '250 TABLE'. Strong adapts Agent47/32 sparse ngram and Agent48 block FAR; adds exact-replayed hash-assisted cycle candidate search. Candidate holdouts include both late queries (must expand multi-hole cases) and unclassified machines.

D0=8 and 9 have zero stage-2 open leaves. All their late replay leaves (85 exact tables: 48 hole cases and 37 translated cycles) now have a kernel-checked weighted Cover at B=3000. Only one late hole has more than one unassigned slot, and its full 24 ordinary children plus the halt branch are checked. The abstract ngram/block and earlier census leaves still require parent integration.

## Exact second-level reduction map

Every one of the nine hard D0 children in `D1ZeroRD.cover` now has an exact
kernel-checked next-hole reduction.  Across these children there are 196
TNF-admissible ordinary actions at the second level.  Exact short-cycle audits discharge
94 actions immediately, leaving **102 explicit grandchild Cover obligations**.

| D0 code | next hole / step | hard second-level codes | hard count |
| --- | --- | --- | ---: |
| 2 | A1 / 7 | `[0,2,6,8,9,10,15,16,17,18,19]` | 11 |
| 6 | C1 / 7 | `[0,2,4,6,9,15,16,17,18,19]` | 10 |
| 8 | C1 / 8 | `[1,2,3,6,16,17,18,19]` | 8 |
| 9 | C1 / 8 | `[2,6,16,17,18,19]` | 6 |
| 10 | C1 / 8 | `[0,1,2,3,5,6,7,16,17,18,19]` | 11 |
| 16 | E0 / 6 | `[2,6,9,12,14,15,16,18,20,21,22,23]` | 12 |
| 17 | E0 / 6 | `[2,6,8,9,10,14,16,18,20,21,22,23]` | 12 |
| 18 | E0 / 6 | `[0,1,2,3,5,6,7,9,11,12,14,16,17,18,19,20,21,22,23]` | 19 |
| 19 | E0 / 6 | `[0,2,4,6,8,9,10,16,18,20,21,22,23]` | 13 |

The source modules are [D1SixReduce.lean](D1SixReduce.lean),
[D1EightReduce.lean](D1EightReduce.lean), [D1NineReduce.lean](D1NineReduce.lean),
[D1LateD0Reduce.lean](D1LateD0Reduce.lean), and
[D1RemainingD0Reduce.lean](D1RemainingD0Reduce.lean).  Pinned source CI
[46137136069](https://github.com/FlareZ123/bb6/actions/runs/46137136069) independently
accepted all nine reducer theorems with only `propext`, `Classical.choice`, and
`Quot.sound`.  D0=8 also has the earlier focused source gate
[46136123205](https://github.com/FlareZ123/bb6/actions/runs/46136123205), artifact
15259537646.

[D1SecondLevel.lean](D1SecondLevel.lean) composes the nine reducers back through
`D1ZeroRD.cover`, while [D1SecondLevelFrontier.lean](D1SecondLevelFrontier.lean)
packages the residuals into an explicit 102-element `List PartialMachine`.  Pinned
source CI [46138720868](https://github.com/FlareZ123/bb6/actions/runs/46138720868),
retained artifact **15260946325** (SHA-256
`f1414f86d5fcf02e8b7c2d31fdb8e9bd712d3ed81bc70313c4a837a7cafdc420`),
accepted `frontier_length = 102` and
`BB6.Agent6D1SecondLevelFrontier.cover_of_frontier`.  Thus for every weighted bound
`B ≥ 14`, Covers for all 102 listed machines imply a Cover of the whole normalized
D1=0RD cylinder.  The exported theorem uses only `propext`, `Classical.choice`,
and `Quot.sound`.  This is a conditional frontier theorem rather than a claim that all
102 grandchildren are already decided.

## D0=8 and D0=9: source-accepted second-level child closures

Both cylinder reducers `D1EightReduce.cover` and `D1NineReduce.cover`
are source-accepted, using exact blank first-hole step-8 semantics.
For D0=8, 12 of 20 TNF-admissible C1 actions have short-cycle
certificates; eight actions `[1,2,3,6,16,17,18,19]` initially
remain. At weighted bound 3000, the complete child Covers
for C1=1,3,6 are source-accepted and composed in `D1EightFive.cover`
([CI 46138910273](https://github.com/FlareZ123/bb6/actions/runs/46138910273)).
The additional C1=17 whole-child Cover is source-accepted by
[CI 46139905624](https://github.com/FlareZ123/bb6/actions/runs/46139905624),
artifact 15262091078. `D1EightFour.cover` consumes it, leaving
only **[2,16,18,19]**. Its entire source and axiom profile are accepted
as part of [CI 46147351683](https://github.com/FlareZ123/bb6/actions/runs/46147351683).
All four remaining children subsequently passed CI (runs 46147044639, 46147047904, 46147051530, 46147054693). `D1EightAll.cover` now compiles locally against their accepted artifacts and proves the **whole D0=8 parent Cover at weighted 3000**, with only standard axioms. This local composition has not yet had a fresh CI source-closure run.

For D0=9, 14 of 20 C1 actions have short-cycle certificates.
C1=2 and C1=6 have fully checked child Covers (artifacts
15260522869, 15260548085). The source-accepted `D1NineFour.cover`
leaves **[16,17,18,19]**. Three of these four have independently
accepted whole-child certificates in the D9 rest bank (C16,C18,C19).
The final C17 child has now compiled in full locally (121,579 terminal TNF leaves, 507 bank modules and 150 grouped tree modules), with the standard axiom audit. See [D9 pipeline](d9-pipeline/README.md). All six exact C1 child Covers are now established and [D1D9Parent.lean](d9-pipeline/D1D9Parent.lean) locally compiles the complete D0=9 parent at weighted 3000, standard axioms only.

The exact **102-grandchild** conditional reduction for `B≥14` was
accepted at [CI 46138720868](https://github.com/FlareZ123/bb6/actions/runs/46138720868).
Consuming five child Covers yielded the accepted fixed-3000
`D1SecondLevel97.cover_of_frontier`
([CI 46139540619](https://github.com/FlareZ123/bb6/actions/runs/46139540619)).
Consuming D8 C17 and formally lifting the fixed child scores for
**every B≥3000** yields the strongest accepted
`D1SecondLevel96Bound.cover_of_frontier`
([CI 46147351683](https://github.com/FlareZ123/bb6/actions/runs/46147351683),
artifact 15264817299). The exhaustive remaining 96-machine list and
source theorem are in `D1SecondLevel96.lean` and
`D1SecondLevel96Bound.lean`. The 88-residual `D1SecondLevel88OfParents.lean` and 83-residual `D1SecondLevel83Factored.lean` are now source-gated together by [CI 46239726368](https://github.com/FlareZ123/bb6/actions/runs/46239726368), artifact 15301637455 (SHA-256 `9e68786264575cfd0d030e5672d319c75538e64dcab32bb20fc40179e8e1e09f`). The run compiled both modules from source pin `76109fd0b31106ae4f126b0d8eac881cf72d8301` and audited both `cover_of_frontier` theorems with only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or `native_decide` was admitted. `D1SecondLevel83Factored.cover_of_frontier` proves the exact 83-entry residual interface for every `B≥3000`, conditional on seven explicit Covers at 3000: the full D8 and D9 parents plus D0=6/C1=0,4,6,9,16. Only C0 and C16 have full source-gate CI; C4/C6/C9 and the D8/D9 full parents remain locally kernel-checked. This is a source-accepted conditional reduction, not a completed D1=0RD parent, a global roster decrement, or a BB(6) upper bound. The 85-entry factored interface remains a local alternative; no monolithic source-gate join is claimed.

The exact certificate bank is reproducible from [late-source.tar.xz.b64](late-source.tar.xz.b64), containing the untrusted generator and two fixed witness manifests. Extract with `base64 -d late-source.tar.xz.b64 | tar -xJf -`. In the accepted normalized artifact 15093190882 build directory, run `python certify_late.py --roots lateRoots.tsv --children lateChildren.tsv`, then `LEAN_PATH=. lean -o D1Late.olean D1Late.lean`. The generated module SHA-256 is 138dfdbc02d63f28ac39d44d9ec19f7d2baecfaab646be83990f0c40b3c05cf3. Local Lean 4.36.0-rc2 checked `BB6.Agent6D1Late.allLate` with only propext, Classical.choice, Quot.sound. The `tables` list is an exact list of the 85 partial-machine roots, not a statement about the complete census partition.

The formerly multi-hole table [7,24,11,24,14,16,8,13,20,1,23,3] first queries B1 at 295 ordinary moves. Its 24 ordinary children partition into four last-hole arrivals at 296 or 297, six translated cycles, and 14 ngram certificates (13 width-2 and one width-5). The exact source `zipCheck` checks the split, every child's table identity, the weighted halt allowance, and the leaf certificate. It needs no remaining hypotheses. Ngram certificates use a compact trie constructor from sorted row keys, with every closure equality reduced by the kernel. No new axiom or trusted discovery algorithm.

The late D0=8 set is 28 hole cases (including this two-hole parent) and 16 cycles; D0=9 has 20 last-hole cases and 21 cycles. The maximum checked arrival is 2782. The full census certificate transports for D0=8 and D0=9 are now locally complete, as above; the global normalized root and canonical roster remain open.

D0=6/C1=4, 6 and 9 now have complete locally kernel-checked Covers at weighted 3000 (352,135 terminal TNF leaves total). The exact 100-obligation residual interface and the factored 86-obligation interface (assuming the earlier D8 and five D9 child proofs) compile. Both remaining two-hole late first-query leaves have exact local Lean Covers at weighted 20,000. See the [D0=6 child closure dossier](d6-pipeline/README.md). C0 and C16 subsequently passed full source CI (46214412844, 46214730608). Five D0=6 child tree integrations remain outstanding (2,15,17,18,19); the 96-residual CI-accepted interface is unchanged. D0=2 has source-checked Covers for all eleven former stage-2 open leaves.

## D0=2: all eleven source-checked hard-leaf Covers

The two-stage census is now preserved by exact table code in [D0TwoHoldouts.tsv](D0TwoHoldouts.tsv). Stage 1: 11,088 ngram, 6,855 block, 405 cycle, 507 first-hole and 356 open candidates (19,211 total). Stage 2 on those 356: 120 ngram, 209 block, 16 first-hole and eleven open. All eleven now have kernel-checked Covers: six nonhalting proofs and five finite weighted Covers. ID3 reaches the sole missing F1 slot after exactly 795,108 ordinary moves, giving bound 795,109; ID27 is resolved by an all-time reset invariant below. The stage-1 and stage-2 finite classifications are not yet collectively certified.

* [D1NestedGrowth.lean](D1NestedGrowth.lean), theorem `BB6.Agent6D1NestedGrowth.two_cover`: ID209 shares the exact nested pair-of-zero recursion with the prior D0=6 hard leaf despite different internal state routes. From blank after eight steps, the E family has left stack `0^(2k+2)101` and empty right stack; arbitrary-tail DP/EP macros prove growth for all k by induction on k+j then k.
* [D1TwoUnary.lean](D1TwoUnary.lean), theorems `cover354` and `cover355`: both tables enter the B family after seven steps with left stack `1^(4k+2)01` and empty right stack. A shared recursion grows the left run by four ones; the general four-zero consuming macro uses two lower-index recursive sweeps. Exact terminal blank return and positive growth are proved independently of any empirical pattern extrapolation.

* [D1TwoLatePair.lean](D1TwoLatePair.lean), theorems `cover6` and `cover7`: the same unary/block return law applies to two distinct transition tables. Each `011` block is consumed, adding five unary symbols. At an all-unary section of length n=3k+a, the sweep leaves a unconsumed ones; residue a=2 reaches the sole missing E0 transition, while a=0,1 return to unary/block sections. The exact blank-connected all-unary sequence is 9,22,49,94,169,294,497. Lean proves first query after 78,752 and 77,850 live steps, respectively, and the weighted bounds 78,753 and 77,851, for all completions. This is a finite-arrival classification, not an infinite-growth proof.

* [D1TwoLate163.lean](D1TwoLate163.lean), theorem `cover`: exact first query of F0 at step 21,697, using 44 independently checked zipper segments and their composition; weighted bound 21,698.

These three nonhalting examples quantify over every compatible completion and arbitrary weighted bound B; the three finite-arrival examples use the indicated concrete bounds. They compiled locally with Lean 4.36.0-rc2 against the existing accepted Raw139 normalized artifact 15093190882, with only propext, Classical.choice and Quot.sound. No full parent closure, fresh dependency build, or global roster cut is claimed.


### ID3: exact final hard-leaf Cover by a reusable local-rule dictionary

For `[7,19,11,0,14,23,2,13,9,16,5,24]`, the generated theorem `A6ID3.readArrival` proves `(knownRun p 795108).map readSlot = some (5,true)`; `A6ID3.cover : Cover (WeightedBound 795109) p` closes every compatible completion via the source last-hole certificate. Both exported theorems compiled locally in Lean 4.36.0-rc2 against accepted artifact 15093190882, with only propext, Classical.choice, Quot.sound. The 407 distinct local rules cover 49,695 ordered applications (49,694 of length 16 and one of length 4). All 50 replay shards and the final consumer compiled. This is the last of the eleven hard leaves, not the whole D0=2 parent.

[A6BitTrace.lean](A6BitTrace.lean) uses length-free binary naturals for the two zero-padded tape halves, proving exact commutation with the original projected run and transport to knownRun. [A6WindowMacro.lean](A6WindowMacro.lean) checks a finite window with explicit left/right lengths and proves arbitrary-tail extension via division and remainder by two. Each Rule carries its own kernel proof of the strict finite-window run. The replay checks only matching prefixes and reattaches untouched quotient tails; the local proof is shared by every occurrence. Unlike repeated-block sweep replay, a local rule may execute an arbitrary finite mixed-direction word. This exploits recurrent short windows even when the large tape does not exhibit repeated homogeneous sweeps.

Copy the two Lean files and [genID3.py](genID3.py) into the extracted normalized artifact's build directory, set LEAN_PATH to that directory, compile A6BitTrace and A6WindowMacro to .olean, then run:

    python3 genID3.py > modules-id3.txt
    while read -r m; do lean -o "$m.olean" "$m.lean" || exit 1; done < modules-id3.txt

The deterministic Python generator is untrusted: every rule and replay equality is checked using rfl, and eval_reach joins the exact primitive-step costs. Local blob SHA-1s of the compiled inputs are 1f35fdcf1041cfbf650134a323d6a0d51af85002, 5fe466b4b376e6d0c200b07e75bf387ae6ceb2d6, and 3a0fdd6dd0d1a8da581c71ca60f83e2fba58fcdb respectively. No fresh upstream dependency rebuild or canonical roster reduction is claimed.

## Exact symbolic closure of D0=1LB hard two-hole leaf

D1SixGrowth.lean proves all completions of [7,24,11,24,14,17,6,13,9,22,20,12] nonhalting (A1 and B1 are arbitrary). It is the only stage-2 unclassified leaf in the D0=6 branch before late-child expansions. It proves two parameterized local return maps with arbitrary untouched tails, using pairs of zeros z(k)=0^(2k). E(k) fills the adjacent right zero with one, without changing its left stack. D(k,j) transfers a zero pair from the right to the left between two one-markers, changing control D→E. The nested induction on k+j and k is essential: D(k+1,j) uses E(i) for i≤j, E(k), and D(k,j+1). The latter preserves the sum and reduces k; all E calls reduce the sum. From blank after 8 moves, E has left stack z(1)101, right empty; positive return maps increase k forever. The exact theorem BB6.Agent6D1SixGrowth.cover is valid for arbitrary B. All source compiled locally, standard axioms only.

TNFGraph.lean supplies a source-proved closed-state subset leaf. NormalizedPrefixAudit.lean combines graph closure, exact imported covers, existing zipper prefix sharing, and normalized first-query branching. It extends the existing approaches (in particular Agent32's packed normalized prefix checker) with these leaf forms; no independent novelty claimed for normalization or prefix sharing. Its sound theorem is locally kernel accepted, with only the standard axioms. These are integration tools, not full parent closure.

## Checked sweep replay and new side-cycle candidates

[CheckedSweepTrace.lean](CheckedSweepTrace.lean) verifies strict finite windows (no read outside either explicit frame), lifts one-window steps through arbitrary untouched tails, checks sweep actions, and composes their exact costs in `eval_sound`. [PackedSweepTrace.lean](PackedSweepTrace.lean) represents lists by their length and little-endian binary natural; it proves packed prefix removal, logarithmic repetition and exact equivalence to the list evaluator, including `reach_extend` and `reach_read` in the original known-run semantics. Both compiled locally on Lean 4.36.0-rc2 against artifact 15093190882; standard axioms only. This infrastructure is exact proof checking. A6Trace335.cover is now kernel checked (first query F0 at 64,089; weighted bound 64,090).

## Source-checked translated cycles (77,78)

OneSideSweep.lean proves strict one-sided replay with arbitrary older left tail and positive growth. D1TwoCycles.lean proves both covers (any weighted bound). Blank entry 32835/30903 and period 16333/15373, respectively; common 64-cell retained prefix W, common 107-cell inserted word V, and common 189-cell older tail T. The exact period equality is `forall L, run0 p period ⟨3,W++L,[]⟩ = some ⟨3,W++V++L,[]⟩`. This gives an unbounded sequence of live returns, not an inference from long simulation. All compiled locally on Lean 4.36.0-rc2, accepted artifact 15093190882; axioms propext, Classical.choice, Quot.sound. No full parent cover.

Reproduce generated source modules: `python discover.py 335 77 78` then `LEAN_OUT=PATH python genshard.py 335 77 78 > modules.txt`. Build CheckedSweepTrace, PackedSweepTrace, OneSideSweep against the normalized artifact, then compile each module in modules.txt in order (`lean -j2 -o MODULE.olean MODULE.lean`), then D1TwoCycles. The generated data and shards are independently checked by Lean, with rfl in each exact action-list evaluation. Monolithic replay exceeded memory; splitting into 500-action modules (25 actions per declaration) succeeded. ID27 previously reached 1e9 live steps without a hole (75,134-cell span); the all-time proof below supersedes that simulation.

## ID27: complete all-time counter/reset nonhalting proof

Exact codes `[7,16,11,9,14,1,2,13,20,24,8,15]`. [D1TwentySeven.lean](D1TwentySeven.lean) proves `BB6.Agent6D1TwentySeven.cover (B : Nat)` for every weighted bound and every compatible completion. Local Lean 4.36.0-rc2 checked the exact source against accepted original-source compiled artifact 15093190882; `cover` depends only on propext, Classical.choice, Quot.sound. `blank_seed` and `nextGood` depend only on propext and Quot.sound. No fresh dependency rebuild or canonical parent cut is claimed.

The projected zipper stores its scanned cell at the front of the left list. Put P=001010001000100100101001, W=0010000100010, V=010, U=1001. Let S(x,n,L) be state C, left list P W^(x+1) V^(2n) 000 L, right list empty. The authentic blank orbit reaches S(0,15,L0) after exactly 13,178 live steps, with L0=100001010011001100110011000000100011001. The invariant Good comprises S(0,n,L) for every n>=2 and arbitrary L. The ordinary return S(x,n+1,L) -> S(x+1,n,U L) costs 124x+48n+519. Iterating gives S(n,0,U^n L), leaving at least two U blocks available for the reset. The first boundary sweep and transfer phase consume all W blocks, growing an archive of 0011 blocks. For starting n>=2 their exact endpoint is state C, left list P (001)^(3n+6) 00001 (0011)^(n+1) 0001 U^(n-1) L, right list empty. The parity split is complete: if 3n+6=2x+6, resetEven returns to S(0,x+2,100101 T) for arbitrary archive T; if 3n+6=2x+7, resetOdd1 and resetOdd2 use the first three archive blocks (available since n>=2) and return to S(0,x+6,10000101 T') for the remaining tail T'. Both returns have positive cost and preserve Good. Unbounded live prefixes then imply NeverHalts for all compatible completions. All nine local exact macro identities, arbitrary-tail transfers, drain, parity case split, positive return, and blank seed are kernel checked.
