# Raw30 — quotient-aware exhaustive first-hole cut

**Current status (1 December 2026):** Raw30 remains an unresolved representative. Its literal parent is `1RB---_1RC---_0RD---_1LB---_------_------`; the first unassigned C1 query occurs after five ordinary steps. The first-query quotient has 20 canonical ordinary choices covering 24 literal choices by fresh-state renaming. Eight close by translated side cycle. No complete Raw30 Cover or accepted global roster decrement follows from the following conditional reductions.

## Main proof obligations

| C1 branch | Strongest accepted result | Remaining work |
| --- | --- | --- |
| 0LB | Seven child Covers consumed at weighted bound 2000 in [46264887576](https://github.com/FlareZ123/bb6/actions/runs/46264887576), artifact 15312385157; conditional `cover_of_remaining_three` with standard axioms | B1=1LA,0LE,1LE, mass 5 × 25^6 = 1,220,703,125 (20%). Candidate classification is complete; resumable source builds remain. |
| 1LB | Eleven source-accepted child Covers consumed in [46409842160](https://github.com/FlareZ123/bb6/actions/runs/46409842160), artifact 15373668665; `BB6.Agent32Raw30OneLBJoin.cover_of_remaining` | B1=0LE,1LE, mass 4 × 25^6 = 976,562,500 (16%). Candidate classification complete; prepared DAG/shard artifacts survive failed runs 46410214660 and 46410221664. |
| 0LD | Six child Covers consumed in [46590226536](https://github.com/FlareZ123/bb6/actions/runs/46590226536), artifact 15459610300; standard-axiom `BB6.Agent32Raw30ZeroLDJoin.cover_of_remaining` | Exact remaining D1=1LA,0LE,1LE, mass 5 × 25^6 (20%). Full 1RE child passed [46589714374](https://github.com/FlareZ123/bb6/actions/runs/46589714374). All remaining candidates discovery-complete. See [C1ZeroLD.md](C1ZeroLD.md). |

| 1LC | Exact ten-residual conditional cut, nine cycles and one six-hole unary growth theorem, accepted in [46587837566](https://github.com/FlareZ123/bb6/actions/runs/46587837566); artifact 15457319549 | D1=0RA,1LA,1RA,0RB,1RB,1RD,0LE,0RE,1LE,1RE; mass 14 × 25^6 (56%). Final 0RA hard literal has a small reflected three-state FAR candidate; [C1OneLC.md](C1OneLC.md). |

These are separate branches; a child Cover or isolated nonhalting theorem does not dispose of a top-level representative. The next priority is consuming the three remaining discovery-complete 0LD children, and the two remaining 1LB children, into exact parent compositions, not another census. The 1RE full child and its parent consumption are now accepted.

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
