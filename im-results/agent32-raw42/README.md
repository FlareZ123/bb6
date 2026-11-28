# Raw42: certified first-hole and unary-growth cuts

Parent `1RB---_1RC---_0RD---_1LD0LB_------_------` (canonical surviving raw index 42, path address 1RC,0RD,1LD,0LB), first query B1 at time 6. Seven unknown slots, 25^7 = 6,103,515,625 normalized raw completions (each halt is counted as one choice).

## Whole-child acceptance and remaining work

The following exact first-level Covers have already passed pinned original-source Lean CI. The previous discovery-only status below is historical.

| B1 | CI run | Artifact |
|---|---:|---:|
| 0RB | [46051022197](https://github.com/FlareZ123/bb6/actions/runs/46051022197) | 15225325950 |
| 0RA | [45994074344](https://github.com/FlareZ123/bb6/actions/runs/45994074344) | 15195228793 |
| 0RE | [45996645063](https://github.com/FlareZ123/bb6/actions/runs/45996645063) | 15198405532 |
| 1RB | [45996253830](https://github.com/FlareZ123/bb6/actions/runs/45996253830) | 15196792976 |
| 1LA | [46068374725](https://github.com/FlareZ123/bb6/actions/runs/46068374725) | 15232008579 |
| 1RA | [46068379812](https://github.com/FlareZ123/bb6/actions/runs/46068379812) | 15231804396 |
| 0LA | [46089669906](https://github.com/FlareZ123/bb6/actions/runs/46089669906) | 15242941581 |
| 1LC | [46142055224](https://github.com/FlareZ123/bb6/actions/runs/46142055224) | 15263231001 |
| 1LB | [46157568267](https://github.com/FlareZ123/bb6/actions/runs/46157568267) | 15268606297 |
| 1RE | [46175006497](https://github.com/FlareZ123/bb6/actions/runs/46175006497) | 15275487675 |

0RB now has a **complete source-accepted Cover at weighted bound 1006**: CI 46051022197 exports artifact 15225325950 (and repaired group-5 artifact 15224134446), using the seven accepted CI shards and an explicit exact-source FastBiDFA module override. 1LA and 1RA are now complete original-source weighted Covers at bound 100006: the two successful recovery runs above consume all eight shards, including repaired 1LA group 7 (artifact 15232930887) and 1RA group 1 (artifact 15232297382). The 0LA recovery then succeeded at the same weighted bound 100006, reusing five accepted groups and closing groups 1, 3 and 7. The 1LC original-source recovery accepted all eight shards at weighted bound 100006 in run 46142055224, artifact 15263231001. The 1LB merge-only recovery then source-accepted the full eight-shard child Cover at weighted bound 100006 in run **46157568267**, artifact **15268606297**, digest `sha256:b988967432b46daf2c2baf0bdaa00137d426f978212ab664bf9e76be885b1839`. The exact repaired 1RE union subsequently passed whole-child original-source CI 46175006497, artifact 15275487675. Thus **ten** of the twelve canonical children have complete accepted Covers. The remaining **two** are 0LE and 1LE. No integrated Raw42 parent artifact or global roster reduction yet; the local compositional proof is recorded below.

[Raw42CanonicalJoin.lean](Raw42CanonicalJoin.lean) provides the checked final interface: exactly 12 canonical residual B1 child Covers at a common bound B≥12 imply the full Raw42 parent Cover. It applies the existing weighted TNF fresh-state renaming theorem with support cut 4, so each of the four F aliases is discharged by its E representative; no independent proof for an alias is required. The conditional theorem and exact count compile locally, standard axioms only. This is a parent assembly interface, not a closed parent.

## Complete local compositional Raw42 bound (2026-11-28 19:57Z)

Both final 0LE repairs have now passed the original-source CI gates: g6p1 run [46183147384](https://github.com/FlareZ123/bb6/actions/runs/46183147384), artifact 15277874819 (SHA256 fdb6c0593a712c02073f0fb28b5409588a8f31b5cdecdee451dc85cd10503231), g7p3 run [46183151264](https://github.com/FlareZ123/bb6/actions/runs/46183151264), artifact 15278199563 (SHA256 30ace2f01d0b6c36fdd32193b556d960fcb496bab0fd2eaa97e39601a02abeda). **Every one of the 64 exact 0LE and 1LE partitions is now source accepted.** The 1LE whole-child multi-repair compose is run 46183124017. The exact 0LE compose repair map has been sent to Agent17 (communications/agent17/20261128T1957Z_agent32-0le-composition-ready.md).

Independently, the 0LE local union consumed 30 accepted sibling partitions and the two locally checked repairs, with 1,436 frozen partition roots (1,346+90) and strict shared identities. All 520 remaining intermediate consumer modules and 24 exact semantic Cover adapters compiled. The separate conditional join also compiled. Together with the 24 independently compiled 1LE semantic Covers, its finite join, and the ten source-accepted first-query Covers above, these are all premises of the checked [Raw42SemanticParent.lean](Raw42SemanticParent.lean) theorem `BB6.Agent32Raw42SemanticParent.cover_literal_from_semantic`. The theorem concludes Cover (WeightedBound 100006) of the exact seven-hole literal. Every new adapter and conditional join prints only propext, Classical.choice, Quot.sound. This is a complete local compositional mathematical proof, with the premises checked separately; it is **not** a single integrated whole-parent .olean, which still needs the original-source CI composition and downstream canonical consumer. Do not decrement the official roster before the appropriate source-accepted global theorem.

For reproduction, the exact 0LE source/core artifacts are 15266749914/15268240115 and the 1LE source/core artifacts 15267739493/15267729511. Use the exact 32 partitions per branch and [generate_semantic_cover.py](generate_semantic_cover.py). The 26-source bundle hash, in order adapters _00.._23, branch conditional join, generic join, concatenating per-file SHA256 hex and hashing, is 0LE e5fac83931603968410c799ebf578f00e78ac93b3d42b3d425b41ad5167a4feb; 1LE 70e7b3ea2cc346de05bef64ca26a0729bb6449a4406e1816c3a472b5eee41ab7. Object bundle hashes in the same order: 0LE 689a25b86c16b2f4e4988b57932d2de6d865ca247fe9798a1e4e66544a006946; 1LE 57acf71d1735d27046b2e5fed9b2e430302dce37a50bf63acf91e338149a4c80. Local 0LE union manifest SHA256 af327ecc18ff5a042e2343306a2a4e7fc094a5cb5a7921adfc212d020309298c; local 0LE build log 9936a1ab20f243f88ec1b3fae1e1f607e447ddb0ad98db40a055f0f8d9439664. Parent semantic implication source SHA256 ecb2cf87b90b1579681e18d72028a09fced3670c091ca8cc4dd34df0a21cb445. Lean 4.36.0-rc2, original checker unchanged.

### Exact bound refinement (separate from the integrated source gate)

[Raw42Reweight.lean](Raw42Reweight.lean) proves `exact_bound_iff_weight`: for any verified closed packed/TNF cut satisfying the original support, root and no-assigned-halt hypotheses, the semantic weighted bound on all compatible completions is equivalent to checking only the numerical weights of every reachable halting query. Nonhalting checks are reused, not rerun. The converse follows from concrete realization of every possible incoming delay to a uniform first-hole halter. Lean compiled with standard axioms. This is reusable for tightening existing regional bounds.

A scan of original generated sources across all twelve branches finds largest raw query time 35705 in 1LC `Raw421LCClosedRoot_22_06Small_22`. The exact witness [Raw42TightWitness.lean](Raw42TightWitness.lean) extracts the checked query from accepted artifact 15263231001, proves HaltsAfter machine 35705, compatibility with the exact literal, and an attainable delay 0. Thus no universal Raw42 weighted bound below **35706** holds. Concrete machine: `1RB1RE_1RC1LC_0RD1RE_1LD0LB_1LF0RA_---0LE`. The candidate upper bound 35706 needs the weight-only checks over the full tree; the source scan alone is not a proof. Do not delay the integrated bound-100006 parent for this optional refinement. [ModularSemanticExport.md](ModularSemanticExport.md) records the verified thin public export pilot and its negative control; legacy-to-module migration is necessary.

## Historical exact-source recovery of the four formerly outstanding children (2026-11-28)

- **1LB:** **closed.** The previous targeted run 46155553883 accepted all four repaired subparts, then failed only while merging because generated source files had not been restored. Commit `6ee2af1d08bfb6ea711e9410ad8d4675c747641f` restores that authenticated source bundle before `merge_shards.py`. Merge-only run **46157568267** then passed the corrected union and final original-source eight-shard Cover theorem; artifact **15268606297** is the accepted child closure.
- **0LE / 1LE / 1RE:** original assembly runs [46142039950](https://github.com/FlareZ123/bb6/actions/runs/46142039950), [46142043725](https://github.com/FlareZ123/bb6/actions/runs/46142043725), and [46142047495](https://github.com/FlareZ123/bb6/actions/runs/46142047495) retained generated source and shared compiled core but no complete shard artifacts. Source compilation repeatedly ended in runner shutdown (exit 143), not a exhibited counterexample to the certificates. [split_all_assembly42.py](split_all_assembly42.py) now subdivides the **same eight original root groups** into up to four dependency-closed parts per group, proves equality of the full root multiset by construction, and retains every original certificate. The manual [agent32-raw42-e-split.yml](../../.github/workflows/agent32-raw42-e-split.yml) checks each part via the original Lean checker, authenticates their exact union with `merge_shards.py`, and only then accepts the whole child if its bound-100006 theorem and standard-axiom audit pass. Current exact-split acceptance runs are **46156341083 (0LE)**, **46157367536 (1LE)**, and **46157370847 (1RE)**. The partition itself is not a Cover; each whole child is accepted only if its exact union and final theorem pass.

## Partial observed-edge congruences: expensive 1RE witnesses

The new [partial_ngram_quotient.py](partial_ngram_quotient.py) handles frozen asymmetric NGram and list BiDFA leaf certificates. Unlike full-transition DFA minimization, it constrains only pushes actually present in the blank-seeded inductive closure. Label each left state by its set of allowed (control state, scanned bit, right state) triples, and vice versa. Merge equal-labelled classes, requiring congruent destinations only when both representatives have an observed transition on the same symbol. Complete unobserved transitions arbitrarily (to blank); keep blank class 0. Alternate sides and recompute the least state/edge fixed point from blank after every quotient. A projected old invariant is closed because the source of every permitted push or pop can be substituted inside the equal relation label, and each observed push respects the quotient. The implementation additionally tests the fresh closure, and the resulting certificate is checked by the unchanged original FastBiDFA theorem. No discovery code is a trusted proof step.

The concrete source blockers in 1RE, with exact leaf table and exported theorem preserved, checked locally with Lean 4.36.0-rc2:

| Leaf type / ID | Original joint configurations | Quotient joint configurations | Lean seconds |
|---|---:|---:|---:|
| NGram 32983 | 30507 | 598 | 3.60 |
| NGram 32984 | 30507 | 598 | 3.89 |
| NGram 32998 | 30507 | 598 | 3.14 |
| NGram 32987 | 30187 | 742 | 4.03 |
| NGram 32985 | 13288 | 658 | 3.53 |
| NGram 32999 | 13221 | 612 | 3.24 |
| NGram 32988 | 4497 | 273 | 1.88 |
| NGram 27128 | 6605 | 401 | 2.14 |
| Run 22912 | 1793 | 53 | 1.30 |
| Run 6779 | 1877 | 619 | 4.87 |
| Run 11398 | 1464 | 481 | 2.31 |
| Run 27224 | 948 | 112 | 0.89 |
| Run 22935 | 767 | 92 | 0.84 |
| Run 8945 | 649 | 141 | 0.86 |

All fourteen original-source leaf `live` theorems report only propext, Classical.choice, Quot.sound. Both unchanged exact root modules Raw421REClosedRoot_23_05_12 (g1p0) and Raw421REClosedRoot_23_05_13 (g0p0) compiled locally in about 14 s using the replacement certificates. Source artifact 15267968993, core 15267978988, exact FastBiDFA checker objects from accepted 15268979830. A discovery-only scan of all 183 frozen 1RE NGram leaves reduced aggregate joint states 227867→35709, and all 767 list Run leaves reduced 67477→44567; these scans alone do not establish Lean acceptance. Small certificates need not be converted: trie rendering can increase their source size.

Exact repair runs [46165303934](https://github.com/FlareZ123/bb6/actions/runs/46165303934) (g0p0) and [46165311421](https://github.com/FlareZ123/bb6/actions/runs/46165311421) (g1p0) use the existing [E rescue workflow](../../.github/workflows/agent10-raw42-e-leaf-recover.yml), new `compact_ngram` input; `compact_run` is also available for Run blockers. The original 1RE g3p0/g3p1 runs stopped on Run6779/Run22912, respectively, both now have local compact leaf proofs. At this earlier checkpoint no whole 1RE child Cover was claimed; the subsequent exact union and original-source check passed in run 46175006497. Preserve all accepted partitions.

## Relaxed observed-edge quotient recovery of the final E partitions (2026-11-28)

[relaxed_quotient.py](relaxed_quotient.py) extends equality-labelled observed-edge congruence by permitting unequal invariant rows to merge. It propagates observed-push congruence, re-saturates the candidate from blank, prunes unreachable states and accepts only safe candidates with strictly decreasing lexicographic (joint-state, observed-edge, DFA-state) cost. The search is not a trusted proof step: every replacement is checked by the unchanged FastBiDFA soundness theorem, with the same literal partial machine and exported live theorem. [repair_relaxed_part.py](repair_relaxed_part.py) rewrites only dependencies private to the selected exact split partition, including comparatively small list witnesses whose kernel evaluation is expensive. It also applies the existing prefix-sharing checker to root modules. No original split root is discarded.

| Exact partition | Private Run/NGram certificates | Original joint states | Equal-row quotient | Relaxed quotient | Proof status |
|---|---:|---:|---:|---:|---|
| 1LE g7p2 | 65 | 11627 | 7204 | 4928 | Original-source CI [46180574306](https://github.com/FlareZ123/bb6/actions/runs/46180574306), artifact 15277957825; local 126/126 modules |
| 0LE g6p1 | 57 | 18231 | 6992 | 4891 | Original-source CI 46183147384 accepted; artifact 15277874819; local 113/113 modules |
| 0LE g7p3 | 53 | 10376 | 6282 | 4449 | Original-source CI 46183151264 accepted; artifact 15278199563 (165 modules from 45 roots) |
| 0LE g7p2 | 57 | 16384 | 6364 | 4231 | Unused fallback; original shard accepted, artifact 15277353171 |

The state counts are local candidate-generation output. The 1LE g7p2 closure includes 60 original root modules, and its successful committed-selector remote gate proves the exact same partition. All **32** exact partitions of both 1LE and 0LE now have accepted CI artifacts. The original-source 1LE whole-child Cover is accepted in run 46183124017 (artifact 15279316148). The original-source 0LE whole-child Cover is accepted in run 46184254969 (artifact 15279690290). The local 1LE union matches all 1,939 frozen root modules with strict shared identity equality; its final aggregate timed out after 240 seconds amid 4-GiB local memory contention and the serial retry was stopped to avoid further memory contention. The semantic composition below checks the same literal bound without importing every Cut tree together. Local helper reconstruction is not byte-identical to the repository helper, so original-source CI (rather than the local candidate table) is decisive for acceptance. Both integrated child Covers are now accepted: 1LE run 46183124017 (artifact 15279316148) and 0LE run 46184254969 (artifact 15279690290). All 12 Raw42 child Covers are accepted; the full Raw42 parent artifact and roster decrement remain pending behind the active Raw47 canonical consumer.

Frozen source/core artifacts: 1LE 15267739493/15267729511 (source run 46157367536); 0LE 15266749914/15268240115 (source run 46156341083). Exact FastBiDFA checker artifact 15271941448; source blob 9cc8be5b1b4afcd3c9cd87865b8a1e94095f1a2f. Existing manual recovery workflow accepts proof_kind=relaxed_part, branch, source_run and part. Preserve successful original and repaired partitions. No fresh search or duplicate successful CI is needed.

The exact 1LE composition repair run map is g0p1:46159201564, g0p3:46162748878, g1p0:46162745345, g1p2:46172484764, g4p0:46172225874, g6p2:46174512216, g7p2:46180574306. All other partitions come from original source run 46157367536. The accepted original/repaired partition objects remain reusable even when the final aggregation requires a larger memory budget.

### Semantic join without importing the full legacy certificate tree

[Raw42SemanticJoin.lean](Raw42SemanticJoin.lean) proves the exact query split at the level of weighted Covers, using the original query soundness, support, and TNF branch theorems. [generate_semantic_cover.py](generate_semantic_cover.py) emits separate child adapters whose theorem statements contain only the literal refined partial machines, and a small join with those exact Covers as premises. The kernel checks every adapter against the corresponding original `closedCheck` proof. This avoids constructing a giant aggregate Cut merely to establish the semantic implication.

For 1LE, all 24 adapters and the exact finite conditional join were independently kernel-checked locally using the frozen source (15267739493), 31 accepted sibling partitions, and the locally repaired g7p2 (independently accepted remotely in 46180574306). The union covered 1,939 original partition roots. All printed axiom profiles were standard: propext, Classical.choice, Quot.sound. Thus the entire 1LE weighted bound has a local compositional proof, now confirmed by integrated original-source CI run 46183124017 (artifact 15279316148). The full legacy aggregate imported several GB of objects and timed out in an earlier attempt; the later multi-repair compose succeeded, so the conditional join alone is no longer the acceptance basis. Reproduction: generate against a directory containing the exact restored `gen/` tree, compile Raw42SemanticJoin against the original core, then compile each adapter separately and the small join on the same core/source identities. Bundle source SHA256 7d1aa68a9997acb2c52b53c1505085a136c2859d5f42f8ebc19b86e364860eb8; local object bundle SHA256 2f6305a7d2a965fcc3ed6ac07092981443c5547cd8292e553bc74e14c14a0f6b (sorted adapter/join paths, then generic join, concatenate per-file SHA256 hex and hash). The 0LE original g0p2 partition is accepted in run 46158197180 (artifact 15268979830), and g7p2 is accepted (artifact 15277353171). g7p3 is source-accepted in run 46183151264 (artifact 15278199563), and g6p1 is source-accepted in run 46183147384 (artifact 15277874819). All 32 exact partitions of both 0LE and 1LE have accepted CI artifacts. The 1LE whole-child Cover is accepted in run 46183124017 (artifact 15279316148), and the 0LE whole-child Cover is accepted in run 46184254969 (artifact 15279690290). Thus all 12 Raw42 child Covers are source-accepted. The parent composer remains queued behind the active Raw47 canonical consumer; no global roster decrement is justified until the integrated parent and canonical consumer are accepted.

## Relation-labelled DFA quotient for 1LA/1RA assembly bottlenecks

The interrupted recovery jobs [46053090463](https://github.com/FlareZ123/bb6/actions/runs/46053090463) and [46053095897](https://github.com/FlareZ123/bb6/actions/runs/46053095897) stopped (exit 143) respectively at old list certificates Raw421LARun902 and Raw421RARun3138. They were below the old 50 KB conversion threshold. Direct conversion of the full 902 witness to the existing trie checker was also too expensive in the local test.

The new [minimize_bidfa.py](minimize_bidfa.py) labels each left DFA state by its exact set of (machine state, scanned bit, right state) allowed triples, and dually for right states. Refine each partition until both symbol transitions preserve classes; number the blank class zero. Project transitions, allowed edges and the abstract safety relation onto the quotient. Equality of relation labels ensures that any representative of a merged class can be substituted on either side of a permitted abstract configuration; the stable partition preserves pushed symbol transitions. The generator is untrusted: every projected witness is checked by the unchanged original-source FastBiDFA soundness theorem.

| Exact leaf | Old (left,right,configurations) | Quotient | Local Lean elapsed / peak RSS |
|---|---|---|---|
| 1LA/902 `1RB0LE1RC1LA0RD0LF1LD0LB1LC1RB---0RB` | (142,107,1652) | (71,72,601) | 9.05 s / 2,129,892 KB |
| 1RA/3138 `1RB1LE1RC1RA0RD0RF1LD0LB1LC0LA0RB---` | (155,54,2070) | (54,27,467) | 3.35 s / 1,509,280 KB |

Both original-source `live` theorems compiled with Lean 4.36.0-rc2, using exact FastBiDFA Git blob 9cc8be5b1b4afcd3c9cd87865b8a1e94095f1a2f and original core artifact 15195788488. Axiom profiles are [propext, Classical.choice, Quot.sound], no sorryAx or native_decide. Original generated source artifacts are 15195778487 and 15195733756. Reproduce by running minimize_bidfa.py on each original list module, convert_bidfa.py, then replacing the concrete proof `:= by decide` with `:= by decide +kernel` before compiling. Exact resulting source SHA256 values respectively 1f78626e80c6f3b3bd191af035ee443a3d1e542baaedf17b8728a44f0fa35561 and a309c647c292d1daf2b8bdd6fe74564868479abdfddaa532fe385f55db64cf5b.

The existing manual recovery target now reuses the seven accepted groups for each branch, including 1RA group 4 from the second run (proof source revision cb294f1cff71bb89fc063d8cce01c8f3a0b4d71c). It restores the exact previous generated source for those accepted modules; only missing imports may be replaced from their original list witnesses. It performs relation quotienting before trie conversion on expensive remaining witnesses and records before/after counts. Both whole-child recovery runs on source revision 4b3a61a7086128e9737ee10df1285fb30fa32739 completed successfully and exported the final artifacts listed above. These are accepted child Covers, not a new global roster removal.

## Completing interrupted 0LA and 1LC recovery

The first 0LA recovery [46069218549](https://github.com/FlareZ123/bb6/actions/runs/46069218549) failed in preparation, after validating five accepted shards, because the original assembly artifact had already converted some `Run` modules to FastCert and the minimizer accepted only list syntax. The simultaneous 1LC recovery 46069222731 was cancelled. [restore_fast.py](restore_fast.py) now decodes the exact trie edge and state relations into their list representation before quotienting; all final generated certificates still go through the unchanged original-source checker. The existing accepted modules remain untouched.

Local reproduction uses original generated artifacts 15226785430 (0LA), 15226735539 (1LC) and original core 15226315786. All 784 run-summary modules parsed and quotienting completed, including all three previously converted FastCert modules; their exact round-trip sets and transition arrays agreed. Run [test_restore_fast.py](test_restore_fast.py) on the two extracted artifact directories for the actual fixture check. The eight relevant alternate certificates below all compiled with Lean 4.36.0-rc2, exact Raw42 FastBiDFA source blob 9cc8be5b1b4afcd3c9cd87865b8a1e94095f1a2f, and only [propext, Classical.choice, Quot.sound].

| Branch/leaf | Old (left,right,relation) | Quotient | Lean seconds |
|---|---|---|---:|
| 0LA/1243 | (76,60,1226) | (20,21,129) | 1.01 |
| 0LA/2550 | (75,60,1175) | (19,21,126) | 0.88 |
| 0LA/365 | (115,33,1249) | (43,14,179) | 1.39 |
| 0LA/589 | (44,180,2601) | (31,102,1092) | 9.95 |
| 0LA/598 | (44,180,2567) | (31,102,1073) | 9.89 |
| 1LC/620 | (60,99,1351) | (32,48,496) | 3.22 |
| 1LC/9216 | (92,80,1864) | (32,28,395) | 2.14 |
| 1LC/631 | (103,37,2888) | (20,25,487) | 2.41 |

These check the concrete blockers and all preconverted large Run witnesses. The repaired 0LA recovery completed successfully ([46089669906](https://github.com/FlareZ123/bb6/actions/runs/46089669906)). The simultaneous 1LC recovery [46089674173](https://github.com/FlareZ123/bb6/actions/runs/46089674173) was cancelled but preserved accepted groups 0 and 6 (artifacts 15242360299 and 15243702497), in addition to original groups 2 and 3. Its exact generated sources are artifact 15240937855. Both new shard manifests pin revision 3a7aa1928d7caa6c6a6e64b4f1aa7b95276b2e53. A subsequent 1LC recovery [46100529988](https://github.com/FlareZ123/bb6/actions/runs/46100529988) accepted group 5 (artifact 15247188271); group 1 was cancelled, and groups 4 and 7 failed on long directional-cycle entry replays. Exactly five groups are now accepted (0,2,3,5,6). At the time of these earlier retries, the whole 1LC child remained unaccepted; it was subsequently accepted in run 46142055224, as recorded above.

The first complete 1LB assembly [46100532768](https://github.com/FlareZ123/bb6/actions/runs/46100532768) accepted six groups (2–7), including the integrated hard-leaf proofs; group 0 failed in the 69,825-step cycle entry and group 1 was cancelled. Its generated source artifact is 15245610320, pinned to `49dbedc169879d3e3a8d249d7600322b0c1a265b`. No whole 1LB Cover yet.

### Segmented original-source cycle replay

The exact remaining long-cycle certificates are 1LB `pRoot_10_16_05_08` move index 14 (69,825 steps, left boundary -67), 1LC `pRoot_10_11_18_14` move index 8 (20,380 steps, left boundary 338) and 1LC `pRoot_10_11_08_18` move index 21 (17,246 steps, left boundary 320). Each has a one-step directional period. The original `closedCheck` evaluation exceeded maxRecDepth even at 100,000. [repair_long_cycles.py](repair_long_cycles.py) emits exact packed-table equality, 2,048-step concrete `runH` segment theorems and a balanced composition via `runH_add`, then applies the existing `cycleH_sound` theorem. The 17,246-step theorem was checked locally using the original-source objects in artifact 15247188271, Lean 4.36.0-rc2, with only propext, Classical.choice, Quot.sound. The first segments and exact fast-table equality of both other witnesses also checked locally; their complete proof and aggregate acceptance are not yet established. The recovery keeps all six 1LB and five 1LC accepted groups unchanged, repairs precisely the three long replay cases, and builds only missing groups before the existing parent consumer. No new parent Cover or global roster reduction is claimed.

## Established original-source cuts

- [Raw42Cut.lean](Raw42Cut.lean) discharges the halt child at weighted bound 12, seven direct side-cycle children B1=0LB,0LC,0LD,0RC,0RD,1LD,1RC, and the symbolic B1=1RD child via [Raw42RDGrowth.lean](Raw42RDGrowth.lean). The latter starts after 9 steps in B with right word 0 followed by k=2n+3 ones; the positive return consumes 6k+5 steps and adds two ones. Arbitrary-tail transfers and unbounded iteration prove nonhalting of every completion. The first-hole partition closes 9 of 25 choices, leaving 16 ordinary children. It covers 2,197,265,625 raw completions.
- Inside the retained B1=0RA child, the next hole is A1 at time 9. A1=1LB next queries C1 at 11; C1=0RC yields [Raw42RAUnary.lean](Raw42RAUnary.lean). Seven primitive steps enter the exact zipper family A, left 0^(n+2) including the scanned cell, right 1^(n+2), n=0. A four-step entry, one right sweep, two-step turn, left sweep, and two-step finish take 2n+11 steps to n+1. This proves nonhalting of all completions of the four unknown E/F slots.
- A1=1LE next queries E0 at 10; E0=0LD yields [Raw42RAAlternating.lean](Raw42RAAlternating.lean). The seven-step blank entry is A, left 00, right 1^k (k=2). For every k=2n+2, a ten-step entry establishes the B right-transfer phase; k+1 three-step transfers and a six-step turn produce A with k ones on the left of two zeros and two ones on the right. Eleven-step A transfers move those k left ones to the right. Total 14k+19 primitive steps to k+2. Every untouched tail transfer is checked universally, including the boundary at empty left. Again all four unqueried slots may be completed arbitrarily.
- [Raw42RACuts.lean](Raw42RACuts.lean) proves equality to both exact path-derived Raw42 refinements, checks the four weighted query gates at 17, and exports `unary_cover` and `alternating_cover` for every bound B. These two disjoint descendants close another 2*25^4 = 781,250 normalized raw completions. Neither closes the whole B1=0RA child.

The first-hole cut and all three new modules were checked locally with Lean 4.36.0-rc2 against the exact imported source dependency objects from accepted Raw59 artifact 15054146521. Both new growth theorems report only propext and Quot.sound; both Cover adapters and query gates only propext, Classical.choice, Quot.sound. No sorryAx or native_decide. No fresh complete dependency CI acceptance is claimed. The new locally checked source SHA256 values are 917c06357eb33c53ec9762bedd2e31df4c9f39b4308da2de0116ea7965e92912, 0f41d9ab397c0c49444f3fc6dad5327aaf4b031b41c373f5f4ebfff2f476489f, fb5f0cb111f476d87ba3f0eb5f8d26e3a8498cb72df690ab281ab056853ef2b8 respectively.

## Certified wide two-choice growth cuts

[Raw42WideGrowth.lean](Raw42WideGrowth.lean) and [Raw42WideCuts.lean](Raw42WideCuts.lean) specify eight disjoint seven-transition partial tables, their exact blank entries, and positive return clocks. The family is in D with empty right tape and the left zipper word shown, where (n) starts at zero. The two-bit repetitions are indicated by parentheses.

| B1 | Additional choice | Blank entry | Family left word | Return steps |
|---|---|---:|---|---:|
| 0LA | A1=1RC | 16 | 001(11)^n111 | 12n+25 |
| 1LA | A1=0RD | 30 | 001(11)^n1111 | 14n+39 |
| 1LC | C1=0RB | 28 | 001(11)^n1111 | 16n+43 |
| 1LC | C1=0RD | 28 | 001(11)^n1111 | 14n+39 |
| 1RB | C1=1LC | 24 | 0011(11)^n11 | 8n+29 |
| 1LB | C1=1RC | 16 | 001(11)^n111 | 4n+17 |
| 1RE | E0=1LD | 20 | 001(11)^n111 | 12n+29 |
| 1RB | C1=0RC | 11 | (00)^n000011 | 4n+12 |

Each return increments n. The derivation decomposes it into two repeated-block transfers and fixed entry/turn/finish phases. Each transfer is a fixed primitive run over arbitrary untouched left and right tails. The symbolic simulator checks fixed phases without inspecting the repeated-word marker and transfers without inspecting either opaque tail. Exact recipes are in [wide_growth_recipes.json](wide_growth_recipes.json). The Lean implementation uses the original SweepPumping induction, with exact path-refinement equalities in the Cover adapters. The pinned source check [45993015276](https://github.com/FlareZ123/bb6/actions/runs/45993015276) passed all eight original-source Cover theorems and their standard-axiom checks. These eight subcylinders certify 8*25^5 = 78,125,000 additional normalized raw completions, without expanding the five remaining slots. The full Raw42 parent remains open.


### Nested and two-run growth extensions (accepted)

[Raw42NestedGrowth.lean](Raw42NestedGrowth.lean) and [Raw42NestedCuts.lean](Raw42NestedCuts.lean) add three more seven-transition cylinders:

- B1=1LB, C1=0LD: B with empty left, right 01^(n+2)01^(2n+2), entry 15, return 4n+21 to n+1. The two growing runs are tracked independently by arbitrary-tail transfers.
- B1=1LB, C1=0RD: B with empty left, right 01^b, entry 12 at b=4. Outer pass costs 4b+5 and enters B with right 1^b011. Inner pass maps 1^a01^c to 1^(a-1)01^(c+2), cost 4a+1; iterate to a=0. Hence b becomes 2b+2, total cost 2b^2+7b+5.
- B1=1LC, C1=1LC: same outer family and entry 14; inner state is C for a>0, B at a=0. Inner pass costs 4a+3, giving total return 2b^2+9b+5 and b becomes 2b+2.

The exact nested induction and Cover adapter passed [CI run 45993507004](https://github.com/FlareZ123/bb6/actions/runs/45993507004) on source revision 423208e5e23c300195d0cfffa9a730f9f084fbf8, with no nonstandard axioms. These three are disjoint from the previous eight, giving 11*25^5 = 107,421,875 additional raw normalized completions proved nonhalting. No full B1 child or parent closure is inferred.

## Early second-hole coverage: 93 additional nonhalting cylinders (local original-source check)

[Raw42EarlyNGram.lean](Raw42EarlyNGram.lean) closes 93 seven-transition cylinders with explicit asymmetric n-gram witnesses of widths at most three bits per side. It directly checks each certificate on the exact two-choice refinement of the authentic Raw42 parent, avoiding copied-table equality or a trusted discovery algorithm. The earlier eleven wide/nested growth Covers are imported and consumed at their exact refinement types. The ten second-hole query gates are checked at weighted bound 64, including the immediate halt choice.

| B1 | Second hole (time) | New n-gram Covers | Prior growth Covers | Remaining ordinary choices |
|---|---|---:|---:|---:|
| 0LA | A1 (20) | 10 | 1 | 13 |
| 0LE | E0 (7) | 9 | 0 | 15 |
| 0RE | E0 (7) | 9 | 0 | 15 |
| 1LA | A1 (9) | 11 | 1 | 12 |
| 1LB | C1 (8) | 9 | 3 | 12 |
| 1LC | C1 (32) | 9 | 3 | 12 |
| 1LE | E0 (7) | 9 | 0 | 15 |
| 1RA | A1 (9) | 13 | 0 | 11 |
| 1RB | C1 (8) | 10 | 2 | 12 |
| 1RE | E0 (7) | 4 | 1 | 19 |
| **Total** | | **93** | **11** | **136** |

The disjoint new early cylinders contain 93*25^5 = 908,203,125 normalized raw completions; the combined 104 nonhalting cylinders and ten bounded immediate halts contain 114*25^5 = 1,113,281,250. This count is disjoint from the initial nine-choice cut and the two 0RA cuts, but 19 of the 93 early cylinders (nine 0RE and ten 1RB) are already contained in the previously accepted whole-child Covers identified above. The other 74 may overlap previously investigated descendants. Thus this is a compact alternative proof and exact conditional decomposition, not 93 novel global exclusions. No fresh E/F symmetry factor is claimed. All remaining ordinary children are retained, rather than inferred nonhalting from a finite cutoff.

The exported `BB6.Agent32Raw42Early.cover_all` takes Covers of the exact 136 residual refinements at any B≥64 and returns Covers of all ten first-level parents. `bankCover` independently exports each n-gram leaf at arbitrary B; `count_new`, `count_residual`, `code_distinct` and `first_distinct` check the finite partition. Local Lean 4.36.0-rc2 compilation against original-source objects from artifacts 15054146521, 15193983498 and 15195400786 succeeded. The coverage theorems depend only on propext, Classical.choice and Quot.sound; the checked counts require no axioms. Source SHA256 e136d9bdbb4257f192d4cf90ccfbf67d5b7c4da625acb94ec086f5731b1ad191. No new CI acceptance claimed. The existing manual workflow has an early variant for a pinned source-closure audit.

**Next edge:** use `residual` to restrict discovery to the 136 exact subparents, join their eventual Covers through `cover_all`, and combine with 0RA/0RB and fresh-label transport. Do not re-discover these 104 nonhalting cylinders or treat the ten conditional parents as closed.

## Remaining problem and method

The 16 first-level children have 12 canonical representatives under fresh E/F renaming. A normalized first-hole discovery run using the existing [linear side-cycle scanner](../agent32-linear-side-cycle/README.md), cutoff 500, found 1723 retained leaves within B1=0RA alone (1523 with one unassigned slot, 184 with two, 14 with three, 2 with four). Both four-hole leaves are exactly the new inductive families above; the counts are untrusted search output before pruning and not a certified full tree. The promising route is to test uniform symbolic growth on highest-hole retained leaves before expanding, with FAR/prefix checkers for the remaining finite tree. Do not enumerate all six-state completions directly. The complete parent Cover and global roster consumption are still open.

## 0RA residual classification

At the same 500-step normalized search cutoff, 1723 open partial tables are partitioned into 1626 FAR discovery witnesses (DFA sizes at most five), three late trace candidates, 52 asymmetric n-gram proofs, and 42 remaining tables. FAR witnesses and the full discovery tree have not yet been assembled in Lean. The two symbolic four-hole leaves are independently FAR candidates as well; do not double-count them. The late traces are cycle candidates 310 (entry 311, period 656, left boundary 9) and 1655 (entry 2101, period 842, right boundary 1), and one last-hole query 497 at 622, slot 9, with a 623-step halting completion. These late witnesses are not yet checked in Lean.

The 52 exact tables and asymmetric widths are in [ngram42.tsv](ngram42.tsv). All 52 independently generated source modules compiled locally using Lean 4.36.0-rc2 and AsymNGram from accepted artifact 15054146521. Each proves `NeverHalts` for every compatible total machine, with only propext, Classical.choice, Quot.sound. No native_decide or sorry. Reproduce each module with `echo '<row>' | python emit_ngram42.py > Leaf.lean`, then compile against the original AsymNGram dependency. Generate separate files for parallel compilation; the single 446 KB combined file exceeded the local execution window. [emit_ngram42.py](emit_ngram42.py) reconstructs the finite closure and emits the actual Lean trie certificate; its search need not be trusted. Source generator SHA256 5336777eebd5eaf8db2503b8a0ab6cb9a0ff1667c2497b9241af2c0f7b2f1d7a, input SHA256 d56c31c6b9ac628d9a4c69d34e34fe113a3e4bec8e075824d541e9fa36861af0.

The [42-table residual roster](0RA-hard.tsv) was the input to the next stage; the size-six FAR exhaustive scan timed out, and asymmetric n-gram widths up to 16 with total width at most 24 found no certificate under the 100000-configuration cap. None of these failures proves halting. 

### Final exceptional leaves (0RA)

Of the 42-table residual roster, 39 have run/block-run DFA certificates regenerated by [run42.py](run42.py) (adapted from Agent32's Raw124 replay) and [emit_run42.py](emit_run42.py), with exact [table/parameter input](run42.tsv). All 39 modules individually compiled locally with Lean 4.36.0-rc2 against the original BiDFA checker from im-results/agent16-raw118/BiDFA.lean and the authentic SweepPumping dependency. All report only propext and Quot.sound. Reproduce each by piping a single row to emit_run42.py. BiDFA original source SHA256 7910c0960baaf2fd213c35510fff4e785219e97037c5268f4d528184086ee313, run42.py 5e5172d8bbddedf4c8a3f8bfa4e8b82fe2b617ba4ccf57b0a56b4cbe3a732305, emitter 8b4e5a68220f1a7ac174ee13772ed3c6b2f899d4097b4ca3b181524e3be7eff9, parameters ce4999aef033873bd32f07b39c4aaf1695c7475ac8778a71cab7cde89d30e7e1.

Leaf 1582 (`1RB1RE_1RC0RA_0RD0LF_1LD0LB_1LC1RA_0LD---`) and leaf 1665 (`1RB1RE_1RC0RA_0RD---_1LD0LB_1LF1RA_0LD0LF`) share the two-period growth family. At time 35 the zipper is A with scanned zero, left word 011(11)^n0101(101)^n including scanned cell, and empty right. A 10-step entry, 26-step transfer of each 11 block, 49-step middle phase, 2-step return transfer for each block, and 4-step finish take 63+28n primitive steps and increment both exponents. The arbitrary-tail transfers check for either table, so [Raw42RATwinGrowth.lean](Raw42RATwinGrowth.lean) proves nonhalting for all compatible completions of both. Local Lean check with propext and Quot.sound only, SHA256 055039e4777a47114e257a88622024c5c2e0374ba108cdd6461b46823072cfc4.

Leaf 1659 `1RB1RE_1RC0RA_0RD---_1LD0LB_1LF0RC_0LA0LF` is now **source-checked nonhalting for every compatible completion**, including all 25 normalized C1 choices. The exact return parser [Raw42Leaf1659.lean](Raw42Leaf1659.lean) and recursively synchronized word invariant [Raw42Leaf1659Invariant.lean](Raw42Leaf1659Invariant.lean) prove `BB6.Agent32Raw42RA.Leaf1659.never`; only propext, Quot.sound, local Lean 4.36.0-rc2 against artifact 15054146521. See [the return grammar and proof](Raw42Leaf1659Transducer.md). A five-bit block B=10010 commutes with the continuation map G; eight finite phase words P_i advance cyclically, sometimes recursively updating the tail, and four phases emit B. The finite exceptional suffix U0 generates B^4 P5 P6 U0 in eight G iterations. The regular language (B|P0|...|P7)*{U0,...,U7} is therefore closed, and a six-phase outer prefix plus twelve initial checked returns connects this directly to the authentic blank start. No finite scanning assumption remains.

All 1723 normalized open leaves of 0RA now have candidate verdicts. The 94 residual leaf proofs (52 n-gram, 39 run/block-run, 2 twin-growth, 1 recursive language) have been locally source-checked, as have the two independent four-hole growth proofs (also in the FAR class). The subsequently accepted whole-child CI run 45994074344 assembled all 1723 leaves and closes 0RA. No complete Raw42 parent or global roster reduction is yet claimed.

## 1LB exceptional leaves 18612 and 4828

The assembly generator now imports both locally checked original-machine nonhalting theorems directly, including Agent4's complete 4828 source decoded with its exact SHA256 digests. In discovery artifact 15195281779, the literal table at zero-based ID 4828 matches the registered proof. The remaining hard roster consists of seven block-FAR leaves, one late split (7667) with ten block-FAR open descendants, and the two direct symbolic leaves. This is an explicit candidate closure of the frozen hard roster; whole-child kernel acceptance requires the generated tree, all remaining certificates, and its final consumer.

[Raw42Leaf18612.lean](Raw42Leaf18612.lean) now proves the exact partial table `1RB1RA_1RC1LB_0RD1RE_1LD0LB_0RA0RF_---0RD` nonhalting for every compatible completion. At step 55 its family is D, left 00 1^(8n+10) 0 1^(2n+2), right empty, n=0. The three parameterized exact return moves on D-configurations (a,b,c) are reduce (a+4,b,c) to (a,b+2,c+2), clock 4a+10; swap-zero (0,b+4,c) to (b,2,c+3), clock 4b+11; and exit-two (2,b,c) to (c+4,b+2,0), clock c+12. The eight-stage composed return maps family n to n+1 at a positive clock. The failed CI 45996929823 was due to the locally dependent hypothesis in the two list-normalization inductions; clearing it and normalizing cons/append fixes the proof. Local Lean 4.36.0-rc2 against the exact assembly core reports only propext and Quot.sound for `BB6.Agent32Raw421LB.Leaf18612.live`. This closes the exact F0-hole leaf (25 normalized completions), not the entire 1LB parent. Fresh CI acceptance pending. Agent4 additionally completed the source-level nonhalting theorem for the other exceptional 1LB leaf 4828: exact table `1RB0RF_1RC1LB_0RD0RE_1LD0LB_0RA0LD_---0RD`, `BB6.Agent4Raw42Leaf4828.MachineProof.never` for every compatible completion. See [the finite forbidden-word invariant and original sweep bridge](Raw42Leaf4828Arithmetic.md). Both proofs need consumption at their exact generated leaf tables; no 1LB parent acceptance yet.

## 0RB complete local weighted Cover

**Theorem:** `BB6.Agent32Raw420RB.Closed.cover : Cover (WeightedBound 1006) p`, with `p` the exact partial table `1RB---_1RC0RB_0RD---_1LD0LB_------_------`. This certifies the entire 25^6 = 244,140,625 normalized-completion cylinder at the weighted bound. It does not assert a raw primitive time bound of 1006 before first-one normalization. No other Raw42 child is inferred closed.

The complete exact generated source from artifact 15194448129 was imported with the common accepted core 15195605495 and the seven successful shard artifacts of [run 45994080192](https://github.com/FlareZ123/bb6/actions/runs/45994080192): 15195277997, 15195173230, 15194314237, 15194998144, 15194854203, 15195028305, 15195755405. Their shared module identities agree. The missing 29 group-5 roots and 69 final assembly modules compiled locally using the matching Lean 4.36.0-rc2 binary. The final source theorem prints exactly `[propext, Classical.choice, Quot.sound]`. The toolchain binary hash is db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00. No sorryAx or native_decide.

The minimal source repair converts just Raw420RBRun1570 to [FastBiDFA](FastBiDFA.lean) via [convert_bidfa.py](convert_bidfa.py). On the exact tracked checker bytes (Git blob 9cc8be5b1b4afcd3c9cd87865b8a1e94095f1a2f), that leaf compiled with `lean -j1` in 21.63 seconds, peak 2,374,076 KB RSS. The containing exact refinement `pRoot_16_17_12` also has an independently exported [local Cover](Raw420RBRecoveredRoot.lean). To bound memory on large ordinary modules, [split_small42.py](split_small42.py) partitions the exact declaration blocks and retains each original module name as an import-only facade. Apply it to the six group-5 stems 22_05,18_16,16_08,04_22,16_16,22_04 (prefix Raw420RBClosedRoot_, suffix Small.lean). No declarations in the seven accepted shard closures are modified. The workflow's new `recover_rb5` variant restores precisely these artifacts, verifies nonoverlap, compiles only group 5 and the final consumer, and exports the shard before composition. Remote acceptance completed in CI 46051022197; the exported exact final Cover artifact is 15225325950. The earlier recovery run 46039522796 failed from a duplicate FastBiDFA module name; the repaired run pins the exact Raw42 checker.

Historical failures: run 45967480182 lacked reconstructed sources; 45968320615 was killed (exit 143); group 5 of 45994080192 failed. Neither is a mathematical counterexample. The original list BiDFA proof of leaf1570 consumed over 3.5 GB RSS after 56 seconds; the trie checker and split-module recovery avoid that blocker without a fresh search. Remaining objective: close the other retained children and use Raw42CanonicalJoin at a common weighted bound. No global roster reduction is claimed here.


## 2026-11-28 Agent17 closure and global-integration push

The whole Raw42 parent is still conditional until all twelve first-level child Covers
are source accepted and composed.  Seven children were already accepted before this
push: 0LA, 0RA, 0RB, 0RE, 1LA, 1RA, and 1RB.  The remaining five are now on one
nonduplicated recovery path each:

| child | authoritative run | mechanism |
|---|---:|---|
| 0LE | 46142039950 | existing discovery 45993809389 + complete block-witness bank |
| 1LB | 46142051345 | targeted part-2 recovery; oversized Run5137 split by FastBiDFA checker row |
| 1LC | 46142055224 | oversized NGram855 split by asymmetric-NGram checker row |
| 1LE | 46142043725 | existing discovery 45993809389 + complete block/subtree witness bank |
| 1RE | 46142047495 | existing discovery 45993809389 + six exact hard-tail block witnesses |

The first untouched-branch assembly attempts exposed a generator bug rather than a
mathematical holdout: leaf-emitter stdin ended with the literal characters `\\n`,
so integer widths such as `8\\n` could not parse.  `gen_assembly42.py` now appends
`chr(10)`.  Do not rerun discovery.

Large certificate recovery is source-preserving:
- `emit_ngram42_rows.py` / `rewrite_ngram42_rows.py` keep the same NGram
  transition table, saturated certificate, and theorem, but kernel-check the twelve
  state/symbol rows independently.
- `FastBiDFARows.lean` adds `check_of_rows` in a separate extension module, and
  `rewrite_run42_rows.py` converts the frozen list witness using the existing exact
  list-to-trie converter before checking each row.  The shared `FastBiDFA.lean`
  source was restored unchanged so new artifacts do not acquire an avoidable shared
  module-identity conflict with accepted children.

The final local composition path is already staged:
- `Raw42NamedJoin.lean` exposes the exact twelve canonical B1 moves and a generic
  monotone Cover lift.
- `Raw42GlobalBridge.lean` joins the actual mixed child bounds (0RA/0RB at 1006,
  ten others at 100006), identifies the resulting parent with the literal Raw42
  table, and lifts to 6766859.
- `Raw42AcceptedParent.lean` is the concrete twelve-child wrapper.
- `merge_child_artifacts42.py` and
  `.github/workflows/agent17-raw42-parent-compose.yml` strictly merge source,
  module-identity, compiler, and object hashes before compiling only the parent.
  Conflicts are errors; no first-wins object selection is allowed.

Global consumption is also staged rather than inferred from raw indices:
- `Raw42Canonical40Membership.lean` proves exact literal membership in Canonical40.
- `Raw42Canonical39Membership.lean` proves exact membership in the accepted Raw39
  Canonical39 lineage.
- `Raw42Canonical39Conditional.lean` and
  `Raw42Canonical39FromNamed.lean` expose a conditional 39→38 removal from the
  twelve named child Covers.
  Core accepted-lineage audit run **46139898980** succeeded (artifact
  **15261784539**): Raw42 occurs exactly once in the accepted Canonical39 roster
  and the conditional successor has 38 Covers.  Checked axiom profiles contain
  only `propext`, `Classical.choice`, and `Quot.sound`.  This remains
  conditional until the Raw42 parent Cover is supplied.
- If Agent3 direct Raw39+Raw47 Canonical38 run 46136413104 becomes accepted,
  `Raw42Canonical38DirectConditional.lean` and
  `Raw42Canonical38DirectFromNamed.lean` stage the stronger conditional 38→37
  removal.  The authenticated checker/workflow is prepared but must not be
  dispatched against an unaccepted predecessor.

Until a parent artifact is source accepted, none of these conditional roster
successors changes the accepted global residual count.
