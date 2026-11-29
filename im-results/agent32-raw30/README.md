# Raw30 — quotient-aware exhaustive first-hole cut

**Status:** six complete original-source Lean Covers are now accepted across the Raw30/0LB first-hole refinement: 0LD, 1LC, 1LD, 1RD, 0RE and 1RE. The checked cut already consumes 0LD, 1LC and 1LD. Of the seven residual child hypotheses in `Raw30ZeroLBAssembly`, 1RD, 0RE and 1RE now have complete source-accepted Covers, leaving exactly four children: 0LA, 1LA, 0LE and 1LE. The source-accepted `cover_of_remaining_four` theorem consumes the accepted 1RD, 0RE and OneRE roots, leaving exactly four child hypotheses. Its integrated CI run [46246400037](https://github.com/FlareZ123/bb6/actions/runs/46246400037) passed and produced artifact [15303998658](https://github.com/FlareZ123/bb6/actions/runs/46246400037/artifacts/15303998658), SHA-256 `73e5dfd3014964bf15967748bbb390f2caa5839d33d7115e18c149b568d7f472` (209,254 bytes). `Raw30ZeroLBFourRefine.lean` independently computes the exact four-element residual frontier and proposes remaining literal mass 1,464,843,750 (24%); that stronger exact-frontier/mass check is pending run [46246840793](https://github.com/FlareZ123/bb6/actions/runs/46246840793). The full 0LB parent remains conditional on the four remaining children; `Raw30ZeroLBCompleteAssembly.lean` is prepared to compose their four root Covers once accepted. The previous claim that all eleven hard 0LB leaves had valid original-source nonhalting theorems is withdrawn. `Raw30Pump846`'s second and third right-sweep `rp` prefixes were each missing `[true,false,false]`; the focused combined diagnostic [46245865999](https://github.com/FlareZ123/bb6/actions/runs/46245865999) now verifies the repaired trace (`a=534`, `b=1236`, `z_ok=true`) and the subsequent left sweep (`c1=c2=c3=true`). The production source includes both suffixes (commit `9bed49dc1cb0b74232b24df2dfc525fa29ac36d2`); the full compact ZeroLE child run [46246797648](https://github.com/FlareZ123/bb6/actions/runs/46246797648) failed in the main source-check step and uploaded artifact [15304897084](https://github.com/FlareZ123/bb6/actions/runs/46246797648/artifacts/15304897084) (3,292,471 bytes; SHA-256 `f90caaf39b19a6a2af8c33ba290bb9bfc90659c0ff42ec6e71e587f67b014a21`). The failure reason is not yet diagnosed; do not count ZeroLE as closed. The other ten prior hard-leaf claims require individual source acceptance. Raw30 remains a retained Canonical38 representative, literal table `1RB---_1RC---_0RD---_1LB---_------_------`. The first unassigned query is C1 after five ordinary steps; there are four introduced states, so 20 canonical ordinary choices cover all 24 literal choices via the fresh-state renaming lemma. Eight first-level children close by a translated side cycle.

The [packed bulk pipeline](PackedBulk.md) accounts for all 51,374 initially open leaves of the 0LB child, including three checked FAR witnesses, and generates complete proof-source trees for every expanded 0LB subbranch. Six whole-child Covers are now source accepted. Together with the ten immediate cycles and halt branch, they reduce the exact B1 residual to four children (0LA, 1LA, 0LE, 1LE); OneRE is now source accepted and consumed by the new four-child assembly. See [PackedBulk.md](PackedBulk.md) for artifact IDs, digests, bounds and the exact residual calculation.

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

A deeper candidate cut (four decisions) has 2217 splits, 18920 side cycles, 4608 state-closure leaves and 26016 residual four-hole cylinders, literal mass 20,912,890,625 (13.705472%). **Not yet checked.** The largest monolithic generated child exceeds the local per-command time cap; shard the second-level children and compose their proof terms instead of repeating that evaluation. Prioritize actual complete child Covers or a further proof-carrying reduction, not raw mass alone. The present result does not change Canonical38, determine BB(6), or prove any undisposed completion nonhalting.

## Further progress

The [second certified refinement and hard-leaf investigations](Next.md) reduce the exact conditional frontier to 2,028 cylinders and document eleven hard-leaf candidates, including nested-counter and recursive gap-word invariants. Pump846's two right-sweep truncations now have a repaired production certificate; the focused combined trace passes, but the full ZeroLE child run [46246797648](https://github.com/FlareZ123/bb6/actions/runs/46246797648) failed for an as-yet undiagnosed source/build reason. The full 0LB child Cover remains open pending the four remaining whole-child Covers and final composition. No Raw30 parent Cover or global Canonical38 decrement is established.
