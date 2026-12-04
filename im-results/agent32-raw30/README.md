# Raw30 — quotient-aware exhaustive first-hole cut

**Current status (4 December 2026):** Raw30 remains an unresolved representative. Its literal parent is `1RB---_1RC---_0RD---_1LB---_------_------`; the first unassigned C1 query occurs after five ordinary steps. The first-query quotient has 20 canonical ordinary choices covering 24 literal choices by fresh-state renaming. Eight close by translated side cycle. No complete Raw30 Cover or accepted global roster decrement follows from the following conditional reductions.

## Main proof obligations

| C1 branch | Strongest accepted result | Remaining work |
| --- | --- | --- |
| 0LB | Seven child Covers consumed at weighted bound 2000 in [46264887576](https://github.com/FlareZ123/bb6/actions/runs/46264887576), artifact 15312385157; conditional `cover_of_remaining_three` with standard axioms | B1=1LA,0LE,1LE, mass 5 × 25^6 = 1,220,703,125 (20%). Candidate classification is complete; resumable source builds remain. |
| 1LB | Eleven source-accepted child Covers consumed in [46409842160](https://github.com/FlareZ123/bb6/actions/runs/46409842160), artifact 15373668665; `BB6.Agent32Raw30OneLBJoin.cover_of_remaining` | B1=0LE,1LE, mass 4 × 25^6 = 976,562,500 (16%). Candidate classification complete; prepared DAG/shard artifacts survive failed runs 46410214660 and 46410221664. |
| 0LD | Eight child Covers consumed in [46662226886](https://github.com/FlareZ123/bb6/actions/runs/46662226886), artifact 15494378433; exact conditional `cover_of_remaining` | D1=1LE only (code 18), mass 2 × 25^6 = 488,281,250 (8%). Final discovery-complete child running in [46663998761](https://github.com/FlareZ123/bb6/actions/runs/46663998761). See [C1ZeroLD.md](C1ZeroLD.md). |

| 1LC | Seven child Covers consumed in [46846328066](https://github.com/FlareZ123/bb6/actions/runs/46846328066); exact conditional `cover_of_remaining` | D1=0LE,1LE,1RE (codes 16,18,19), mass 6 × 25^6 = 1,464,843,750 (24%). All three candidate-complete; build continuation pending. See [C1OneLC.md](C1OneLC.md). |
| 0LA | Two child Covers kernel accepted ([0LD](https://github.com/FlareZ123/bb6/actions/runs/46846336173), [1LC](https://github.com/FlareZ123/bb6/actions/runs/46846344268)); parent integration pending | All eleven retained canonical subbranches candidate-complete; two new exact nonhalting growth theorems accepted. See [C1ZeroLA.md](C1ZeroLA.md). |

| 1RE | E0=1LE source-accepted [47301172528](https://github.com/FlareZ123/bb6/actions/runs/47301172528), consumed in [47305617959](https://github.com/FlareZ123/bb6/actions/runs/47305617959); E0=0LE also source-accepted [47304070586](https://github.com/FlareZ123/bb6/actions/runs/47304070586) | First E0 query step 6; ten immediate cycles and fourteen nontrivial exact children. Both accepted child Covers consumed in [47306337526](https://github.com/FlareZ123/bb6/actions/runs/47306337526), leaving 12 exact E0 choices (2,929,687,500 literal completions; 48% of OneRE parent mass). Eleven additional branches scanned; 1LC full child run 47306365922 queued. See [OneREAdditionalCensus.md](OneREAdditionalCensus.md), [OneREOneLE.md](OneREOneLE.md), [OneREZeroLD.md](OneREZeroLD.md), and [onere-accepted.tsv](onere-accepted.tsv). |

These are separate branches; a child Cover or isolated nonhalting theorem does not dispose of a top-level representative. The priority is finishing the final 0LD child, the two remaining 1LB children and the three remaining 1LC children, then composing at the exact parent boundary. Do not equate leaf or child proof acceptance with a top-level decision.

## Proven mathematical infrastructure

The checked depth-three cut contains 173 split nodes, 1605 translated-cycle terminals and **2079 residual cylinders**, all with five holes. Their multiplicity-weighted literal completion mass is **37,724,609,375 of 152,587,890,625 (24.7232%)**. Thus 75.2768% of the parent literal mass is disposed of at weighted bound 1000. `BB6.Agent32Raw30.parent_refinement`, `frontier_count` and `frontier_mass` compiled with the standard Lean axiom profile. The generic cut and source semantics reuse Agent46's canonical-cut artifact.

A second checked refinement closes 39 exact five-hole cylinders: 32 asymmetric NGram, three FAR and four exhaustive subtree Covers (23,124 tree nodes). The resulting conditional parent theorem has **2040 residual cylinders**, mass **37,070,312,500 (24.2944%)**. [Closure.md](Closure.md) documents deterministic reproduction. [Next.md](Next.md) strengthens the exact conditional frontier to 2028 cylinders. [Consolidated.md](Consolidated.md) records ancestor pruning and its separate proof status.

The hard-leaf methods are reusable: [unary growth](OneLBZeroRD.md), [1LB/1RD growth](OneLBOneRDGrowth.md), [1LB/1LD growth](OneLBOneLDGrowth.md), [aligned macro blocks](OneLBZeroLA.md), [two-counter growth](C1ZeroLD.md), and [pair-run joint invariant](PairRunCertificate.md). All-time original-source nonhalting lemmas are distinguished from candidate searches in their dossiers.

## Reproduction and bounded source checks

The original cut uses artifact 15220979453, ZIP SHA-256 `834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2`, Lean 4.36.0-rc2, and the original source semantics. Run the exact generator and emitter:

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

Exact depth-three TSV SHA-256: `6dc20fb9e37baf761b90a729e0f0ba04359962ff19d62fd818f7926c47a05c48`. Generators are untrusted; Lean checks each cycle, query, fresh-label branch and source Cover.

For full six-hole child checks and sharded continuation see [PackedBulk.md](PackedBulk.md). The accepted manifests [oneLB](oneLB-accepted.tsv) and [zeroLD](zeroLD-accepted.tsv) pin artifacts and ZIP hashes. The compose workflow consumes these with exact typed cut children and standard-axiom gates. Runner interruption, candidate success and artifact existence are not substitutes for complete parent proof acceptance.
