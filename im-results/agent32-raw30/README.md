# Raw30 — quotient-aware exhaustive first-hole cut

**2026-11-30, 12:31 UTC:** The distinct C1=0LD parent now consumes three new unconditional six-hole child Covers (D1=0LA,0LB,1LB) and its exact six-residual join passed [46417629318](https://github.com/FlareZ123/bb6/actions/runs/46417629318). Remaining literal mass 10 × 25^6 = 2,441,406,250 (40% of this branch), conditional bound 20000. All nine nontrivial children have been enumerated; eight are discovery-complete, only D1=1RE retains one unresolved one-hole machine. See [C1ZeroLD.md](C1ZeroLD.md) for exact hard-leaf manifests, reproducible candidates, negative results and active gates. The new symbolic nonhalting theorem [Raw30ZeroLDOneRDGrowth.lean](Raw30ZeroLDOneRDGrowth.lean) uses exact recurrence (u,v) → (v+1,u), and passed [46413615408](https://github.com/FlareZ123/bb6/actions/runs/46413615408) with only propext and Quot.sound. No top-level Raw30 roster decrement; neither parent is completely closed. The 1LB/0LE parallel run 46410214660 failed due to runner shutdown after partial compilation; 1LB/1LE remains in progress. Do not treat either as accepted.

**2026-11-30, 11:46 UTC:** Raw30/1LB now has eleven source-accepted child Covers. [Run 46409842160](https://github.com/FlareZ123/bb6/actions/runs/46409842160) verifies `BB6.Agent32Raw30OneLBJoin.cover_of_remaining` against the updated accepted manifest (commit `009f74128b23692f36193abfbec455437f577ba2`). Exactly B1=0LE,1LE remain, with literal mass 4 × 25^6 = 976,562,500 (16% of the branch). Artifact 15373668665, SHA-256 `d6350dce80353cbce790f8c444b35fc2ba668e0966dd9f86aee37c18bb59028f`. Both remaining full builds were terminated by runner shutdown, not a reported mathematical failure; the new prepared-once parallel DAG workflow runs [46410214660](https://github.com/FlareZ123/bb6/actions/runs/46410214660) and [46410221664](https://github.com/FlareZ123/bb6/actions/runs/46410221664). They are not yet accepted Covers.

The distinct C1=0LD branch queries D1 at step 6. Eleven immediate cycle choices and nine nontrivial children were identified. Three six-hole child cuts have complete candidate classifications: D1=0LA (137,501 nodes, 2177 ngram + 483 run certificates), 0LB (88,333 nodes, 1172 + 44), 1LB (87,269 nodes, 546 + 48 + two width-3 aligned block candidates). Source-gated runs [46411706927](https://github.com/FlareZ123/bb6/actions/runs/46411706927), [46411714111](https://github.com/FlareZ123/bb6/actions/runs/46411714111), [46411720966](https://github.com/FlareZ123/bb6/actions/runs/46411720966) are pending. For D1=1RD there are two hard leaves; one has a width-8 aligned block candidate, the other has a symbolic two-counter reset orbit in `Raw30ZeroLDOneRDGrowth.lean`, with a focused kernel gate [46412253652](https://github.com/FlareZ123/bb6/actions/runs/46412253652) pending. None of these discovery-only results reduces the global roster.

**Status (2026-11-29):** seven complete original-source Lean Covers are accepted for Raw30/0LB: 0LD, 1LC, 1LD, 1RD, 0RE, 1RE and 0LA. The successful integrated [CI run 46264887576](https://github.com/FlareZ123/bb6/actions/runs/46264887576) verifies `Raw30ZeroLBRemainingThree.lean` and consumes all seven accepted child Covers. The exact remaining B1 frontier is **1LA, 0LE, 1LE**, with multiplicity-weighted literal mass **1,220,703,125 = 5 × 25^6 = 20% × 25^7**. The conditional weighted-2000 parent assembly `cover_of_remaining_three` and both refinement theorems have only `[propext, Classical.choice, Quot.sound]`. Artifact [15312385157](https://github.com/FlareZ123/bb6/actions/runs/46264887576/artifacts/15312385157), ZIP SHA-256 `d0bf7809d135f9f50755129c872e6345f118957f90134b020b21af2192881e44`, contains the checked composition. Earlier four-residual proof [46246840793](https://github.com/FlareZ123/bb6/actions/runs/46246840793) is superseded by this stronger conditional result.

Raw30 remains a retained representative; literal table `1RB---_1RC---_0RD---_1LB---_------_------`. The first unassigned query is C1 after five ordinary steps; four introduced states give 20 canonical ordinary choices covering all 24 literal choices by fresh-state renaming. Eight first-level children close by translated side cycle. The [packed bulk pipeline](PackedBulk.md) classifies all 51,374 initially open leaves of 0LB at candidate level. Remaining work is original-source compilation and composition, not a new discovery census. The full 0LB parent and Raw30 parent remain open.

The checked depth-three cut contains 173 split nodes, 1605 translated-cycle terminals and **2079 residual cylinders**, all with five holes. Their multiplicity-weighted literal completion mass is **37,724,609,375 of 152,587,890,625 (24.7232%)**. Hence 75.2768% of this parent's literal completion mass is disposed of at weighted bound 1000. This is not a global roster decrement or a complete parent Cover.

The exported theorem `BB6.Agent32Raw30.parent_refinement` holds for every T ≥ 1000 and every compatible completion of the literal parent, conditional only on WeightedBound T for every compatible completion of each exact retained cylinder. The `frontier_count` and `frontier_mass` theorems verify the concrete diagnostic values. All three compiled under Lean 4.36.0-rc2 with exactly [propext, Classical.choice, Quot.sound], no sorryAx or native_decide. The generic cut and source semantics are reused from Agent46's canonical-cut artifact, not modeled independently.

## Strengthened checked frontier

A second checked refinement closes 39 exact five-hole cylinders: 32 asymmetric NGram certificates, three FAR certificates, and four exhaustive subtree Covers (23,124 tree nodes in total). The resulting parent theorem has **2,040 residual cylinders** and literal completion mass **37,070,312,500** (24.2944% of the parent). The additional certified exclusion is 654,296,875 literal completions. All 39 closures and the strengthened parent theorem were locally kernel checked, with only the standard axiom profile. See [Closure.md](Closure.md) for the deterministic reproduction and archived generators. These are conditional parent refinements, not a complete Raw30 Cover or global roster reduction.

## Reproduction (original cut)

Use the original source and compiled dependency closure from artifact 15220979453 (ZIP SHA256 834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2), Lean 4.36.0-rc2. Extract to a dependency directory. From this dossier, in a scratch directory, with REPO and DEPS pointing to the repository and extracted dependencies:

```sh
g++ -std=c++17 -O3 -I "$REPO/im-results/agent32-linear-side-cycle" "$REPO/im-results/agent32-raw30/discover.cpp" -o discover
./discover -1 500 3 root3
python "$REPO/im-results/agent32-raw30/emit.py" root3.tsv .
cp "$REPO/im-results/agent32-raw30/Raw30Base.lean" .
cp "$REPO/im-results/agent46-raw131/Raw131Adapter.lean" .
export LEAN_PATH=".:$DEPS"
lean -o Raw30Base.olean Raw30Base.lean
lean -o Raw131Adapter.olean Raw131Adapter.lean
for f in Raw30Kid*.lean; do lean -o "${f%.lean}.olean" "$f" || exit 1; done
lean -o Raw30.olean Raw30.lean
```

Exact depth-three TSV SHA256: 6dc20fb9e37baf761b90a729e0f0ba04359962ff19d62fd818f7926c47a05c48. Generated data and Lean modules are deterministic and omitted from Git. The untrusted C++ candidate generator reuses the existing exact linear side scanner; the Lean checker proves every cycle, query and fresh-label branch. The emitter checks every preorder node against the literal table and introduced-state count.

## Open proof obligations

A deeper candidate cut (four decisions) has 2217 splits, 18920 side cycles, 4608 state-closure leaves and 26016 residual four-hole cylinders, literal mass 20,912,890,625 (13.705472%). **Not yet checked.** The largest monolithic generated child exceeds the local per-command time cap; shard the second-level children and compose their proof terms instead of repeating that evaluation. Prioritize actual complete child Covers or a further proof-carrying reduction, not raw mass alone. The present result does not decrease the global roster, determine BB(6), or prove any undisposed completion nonhalting.

## Further progress

The [second certified refinement and hard-leaf investigations](Next.md) reduce the exact conditional frontier to 2,028 cylinders and document eleven hard-leaf candidates, including nested-counter and recursive gap-word invariants. Pump846's two missing right-sweep suffixes are repaired, and its production nonhalting theorem is source accepted in [run 46266480391](https://github.com/FlareZ123/bb6/actions/runs/46266480391). The full ZeroLE rerun was cancelled; do not treat its candidate as an accepted theorem. OneLA and OneLE full builds failed at runner shutdown, not a demonstrated mathematical obstruction. The bounded resumable shard pipeline in [PackedBulk.md](PackedBulk.md) successfully preserved 44/117 modules of OneLA shard 0; the resume is queued. The [consolidation](Consolidated.md) removes 52 earlier frontier cylinders by literal ancestor inclusion (new Lean composition pending). The independent [1LB/0RD six-hole Cover](OneLBZeroRD.md) is now source accepted in run 46270069506, artifact 15314359394, at weighted bound 2000 for all 244,140,625 compatible completions. No unconditional Raw30 or global maximality theorem is established.

The neighbouring [1LB/1RD dossier](OneLBOneRDGrowth.md) contains three source-accepted all-parameter growth proofs (run 46270290594) and a complete candidate classification of 107,557 cut nodes, with all 1,416 open leaves resolved by 1,343 n-gram and 73 run/block candidates. The complete source Cover is still open.

### Raw30/1LB additional child progress

The whole Raw30/1LB/1RD Cover at weighted bound 2000 passed [run 46273302713](https://github.com/FlareZ123/bb6/actions/runs/46273302713), artifact 15314709857, SHA-256 `2dff68c4b215e88a9f150dc7ee5b2d4be6fc6f6a1e144b8208cf5433e90e9b90`. The adjacent [1LD child](OneLBOneLDGrowth.md) has a complete candidate classification and an exact inductive growth law for its sole residual. Whole-child source acceptance is pending.
