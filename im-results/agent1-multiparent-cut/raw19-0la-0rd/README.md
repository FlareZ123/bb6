# Raw19 C1=0LA, A1=0RD complete candidate partition

**Status: complete discovery; five independent original-source nonhalting theorems and the generic mixed-cut checker locally kernel-checked. Full child Cover not yet established.** Exact root `1RB0RD1RC---0LC0LA------------------`, introduced states A–D, seven holes. First-query splitting with limit 994 leaves room for the six-state weighted delay at bound 1000. The ordinary source semantics and least-fresh-label renaming theorem are reused from the repository. The global Canonical37 frontier is unchanged.

## Exhaustive candidate census

| Kind | Nodes | Ordinary-label completion mass |
|---|---:|---:|
| Initially unresolved | 10,842 | 1,702,500 |
| Last hole | 98,443 | 4,922,150 |
| Translated cycle | 439,239 | 5,679,639,075 |
| Closed state | 10,284 | 37,775,000 |
| Split (halt alternative only) | 24,297 | 379,476,900 |
| Total | 583,105 | 6,103,515,625 |

Initially open cylinders: 10,425 one-hole, 395 two-hole and 22 three-hole tables. Largest first-query time 239. Stack saturation first finds 10,818 certificates with small fixed grams and run-length/modular summaries, then two with a larger preset. The 22 remaining tables are exactly keyed in [recipes.tsv](recipes.tsv). Seventeen use period-shortening or asymmetric grams; two use a near-prefix plus saturated number of bit transitions and length residue; three use the new phase-indexed far-gram occurrence-set abstraction. **Zero candidate tables remain unclassified**; this is not yet the kernel-checked exhaustive theorem.

## Five newly checked hard leaves

The two stack-count certificates and the three phase-gram certificates independently establish nonhalting from the authentic blank start for every compatible completion of their respective partial tables. All five `Hard0.never` through `Hard4.never` compiled using Lean 4.36.0-rc2 and the original `FastBiDFA.never` bridge, with exactly `[propext, Classical.choice, Quot.sound]`. The concrete joint-state sizes are:

| Exact table | Stack summaries (both sides) | Joint states |
|---|---|---:|
| `1RB0RD1RC0RB0LC0LA0LE1RB1LF---1LA1LE` | C2:3:3 | 310 |
| `1RB0RD1RC1LF0LC0LA1RE---0LF0RE1LB1LD` | C2:3:3 | 336 |
| `1RB0RD1RC1RE0LC0LA1LA---1LF1RA0RA0LF` | W2:4:2 | 825 |
| `1RB0RD1RC1RE0LC0LA1LA---1LF1RA0RE0LF` | W2:4:2 | 1,465 |
| `1RB0RD1RC---0LC0LA1LE1RB1RF0LE1LA1RD` | W2:3:2 | 839 |

A phase-gram summary records a finite near prefix of length k and a bitset, for each residue class modulo p, of nonzero g-grams appearing in the far region. Push shifts the near prefix, rotates the residue bitsets and inserts the gram crossing the near/far boundary. This preserves digit-spacing information that simple occurrence sets and short fixed prefixes lose. The summary design is only a heuristic for discovering finite graphs: the Lean verifier independently checks the blank configuration, push/pop edges, and closure of every abstract joint state. In particular no assumption about the reachable tape's eventual periodicity or counter behavior enters the proof.

## Reproducible proof chain

- [search.cpp](search.cpp): untrusted deterministic candidate discovery and exact recipe replay. The 22 recipes reproduce the same witness states and edges as the exploratory searches.
- [MixedListCut.lean](MixedListCut.lean): packed-prefix and source-checked canonical partition. It accepts inline finite-stack certificates, cycles, state masks, last holes and bounded child theorems. It checks the ordered list of children against all canonical moves, and transfers each fresh-label choice using the existing TNF theorem. `sound` and `cover` compiled locally with only the standard axioms. [MixedCut.lean](MixedCut.lean) is the earlier function-valued alternative; the ordered-list variant reduces evaluation overhead.
- [emit_list.py](emit_list.py): verifies the exact preorder tree, consumes all 10,842 certificate keys exactly once, generates 1,044 proof modules at a cost budget of 1,500 plus the original-source bridge and standalone hard leaves. The first subtree and exact parent equality were locally checked.
- [build_mixed.py](build_mixed.py): disjoint import-closed shard allocation, deterministic source digest, per-object digest, and root assembly. The root exports `BB6.Agent1Raw19LaRd.cover`, a weighted-1000 bound on every compatible completion of `BB6.Agent1Raw19_0La.child ⟨false,true,3⟩`, if and only if the generated root passes Lean.
- [run_mixed.sh](run_mixed.sh): pinned prior accepted artifact dependencies, exact C++ discovery and Lean source compilation. Use the shared manual workflow `.github/workflows/agent46-raw13-cut.yml`, target `mixedCut`, source ref `7d2ad62fa5fd5a8548c602f7bca2730d4aea2b2e`. Eight disjoint shards build the source modules; assembly verifies all shard manifests and checks the exact root.

The whole partition is substantially larger than a normal local proof (583,105 nodes), so it is sharded rather than accepting any externally computed Boolean or using native_decide. No whole-child Cover, full Raw19 Cover or universal BB(6) bound is claimed before source acceptance. The other four A1 branches of the 0LA child remain open.
