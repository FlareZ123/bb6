# Raw36 D1=0LE (D104): corrected canonical census and residual certificates

## Proven results and limits
The earlier zero-open / 86-step candidate report was incorrect. The exact
machine `1RB0LF_1RC0RB_0RD1LE_0LD0LE_1LA1LF_1LC---` makes 1136 ordinary
moves before its halt, with weighted score 1137 for zero blank delay.
`Raw36D104Witness1136.lean` proves that a Cover at 1136 is impossible;
`Raw36D104Witness.lean` independently supplies a 743-score counterexample.
The weighted target for the new tree is 2100. This is **not yet a proved
upper bound**. `Raw36D104Cut.lean` establishes the parent Cover conditional
on 15 children; nine direct children are proved by translated cycles.

## Corrected candidate census
Parent: `1RB---_1RC---_0RD---_0LD0LE_------_------`; cut 5; first unknown
query E1 at ordinary step 6. All 24 E1 branches were run with the corrected
search, short=80, period=60, long=2000, longPeriod=256, maxNodes=1200000.
3,730,560 child tree nodes, 155,439 splits, 2,711,256 cycle leaves, 61,866
internal FAR leaves, 741,895 last leaves, 897,334 possible first-hole halts
at splits, 60,104 distinct OPEN tables. Max observed candidate weighted
score 1142. Sorted OPEN roster SHA256:
`584ea84f4f6594949996c04c132eead34de829d56a8e7ddba234385d10502630`.

Exact disjoint partition of the 60,104 OPEN roster:
- 58,657 FAR candidates via 441 D110 seed DFAs;
- 1,368 structured candidates via 27 D110 parameter families;
- 75 newly discovered/replayed structured certificates, all locally
  independently kernel-checked under Lean 4.36.0-rc2; standard axioms only;
- 3 late translated cycles, locally kernel-checked in Raw36D104Late.lean;
- The sole literal without a census-derived candidate certificate was `1RB1LD_1RC0RB_0RD1RF_0LD0LE_1RA1LE_---0LD`. It now has a source-accepted universal nonhalting proof in `Raw36D104BinaryCounter.lean`: a six-phase runway coupled to a width-(k+3) binary counter, with F0 left genuinely unassigned (outer `none`). Lean 4.36.0-rc2 source closure and the printed-axiom audit passed in [CI 46310633317](https://github.com/FlareZ123/bb6/actions/runs/46310633317), compiled artifact 15330146385.

The 75 new structured rows reside in new-structured42.tsv (42), 
new-structured25.tsv (25), compressed-hard16.tsv (2), compressed-hard6.tsv
(6). The latter eight use explicit replayable finite DFA pairs, not oracle
claims. The 25 were checked after incidence quotient compression; the 42
were checked directly. The 58,657/1,368 inherited candidates and the
full canonical audit tree still need source compilation. No D104 root
acceptance or global frontier decrement is claimed.

## Reproduction
1. Run `node discover.cjs 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23`.
2. Download `found.tsv` from D110 artifact 15266667082 (SHA256
   ed56aa2f9f27a140ad580d3b6f88a8bcfc70a5479eb32fdb29489663b0bdad67)
   and `structured.json` from D110 artifact 15266524122 (SHA256
   a56b0a2558ee5576ce2de4f40069a39349d06e10764ea4aec70a29ed2c9c5560).
3. Run `python prepare_banks.py . /path/to/found.tsv /path/to/structured.json out`.
   This script packages the previously locally reproduced partition; the
   complete end-to-end script itself has not been rerun since packaging.
4. `python compress.py new-structured25.tsv compact25.tsv`; then use
   `python emit.py compact25.tsv /path/to/generated/D104Extra` and similarly
   for the other banks (unique output prefixes give unique namespaces).
   Compile each generated module against the exact existing
   TwoSidedAutomata/FARCheck closure and audit its axioms. The newly
   namespaced emitter is a packaging improvement over the locally tested
   identical proof bodies. Original source-checks used existing D112
   dependency objects. FAR candidates must go through the FAR checker,
   not the Python discovery implementation.

## Source-closure execution

The exact generated tree remains packaged in CI run [46319102770](https://github.com/FlareZ123/bb6/actions/runs/46319102770), artifact 15333199710 (SHA256 `e4a9c61b8edcb033ee0e859d426397cc0d3ffbc4450969fdced02c81558ecd92`). Reuse this inventory; do not repeat the census or regenerate the tree without a demonstrated need.

The first full Kid01 attempts (46319102770 and 46369952031) reached the 12-module first dependency layer, printed standard-axiom theorem reports, then were terminated by runner shutdown before advancing to the region/root layer. The second attempt streamed output and emitted 20-second heartbeats; the heartbeats did not prevent shutdown. This is a compilation/runner bottleneck, not a Lean rejection or a counterexample.

The shared manual workflow profile `raw36-d104` now accepts exact generated bank roots `Raw36D104InheritedNNN` / `Raw36D104ExtraNNN` and recursively named region roots `Raw36D104KidXXS00...` in addition to the 15 child roots and final parent. Bank roots are independently audited for every printed `.never` theorem; region roots are audited for their exact `regionRoot_cover` theorem; D104 child and parent roots audit their exact Cover theorem and no longer inherit the generic 23-theorem minimum. The workflow emits streamed compiler output and heartbeats. `merge_child_closures.py` authenticates bank, region and child artifacts by workflow/run identity, generated inventory hash, exact root source hash, manifest identity and every OLean digest; it records the three root classes separately. Its `d104_child_run_ids` input accepts any of these reusable closures. The final parent join still requires exactly the 15 child roots.

Eight generated bank roots are independently source accepted with standard Lean axioms; each has all eight `.never` reports audited:
- `Raw36D104Inherited167`: [run 46371512687](https://github.com/FlareZ123/bb6/actions/runs/46371512687), artifact 15353874659, SHA256 `ae8a1a9a93adf2c9e84907158c14858401fcb9ae9c88149b5ff51b8dbc42fe0d`.
- `Raw36D104Inherited157`: [run 46371545479](https://github.com/FlareZ123/bb6/actions/runs/46371545479), artifact 15354796687, SHA256 `f9e4f191a844ce7c7049f63625a79f37f19b10ea51874b83bdd18a3b5c2416a3`.
- `Raw36D104Inherited135`: [run 46373137107](https://github.com/FlareZ123/bb6/actions/runs/46373137107), artifact 15355104145, SHA256 `7caa0d7c2015feb9f5d7ac1c189f7fef95c73497e93acaf1d9a8ef96cfdf64f6`.
- `Raw36D104Inherited132`: [run 46374480067](https://github.com/FlareZ123/bb6/actions/runs/46374480067), artifact 15356205581, SHA256 `9b8427231dffcb5e8c779264091eb6d363a900d02363ebe1f3bc846a56601945`.
- `Raw36D104Inherited142`: [run 46374820106](https://github.com/FlareZ123/bb6/actions/runs/46374820106), artifact 15356550476, SHA256 `b3aebd3dc2ade319504920f96a649d1a0041e6e14736752a6fa392bd829048f9`.
- `Raw36D104Inherited077`: [run 46375011135](https://github.com/FlareZ123/bb6/actions/runs/46375011135), artifact 15356625543, SHA256 `221adba2ff9b10cdb74a738ca55375c3758b7016e4c3f258205eb6da74d17858`.
- `Raw36D104Inherited143`: [run 46375905069](https://github.com/FlareZ123/bb6/actions/runs/46375905069), artifact 15356696407, SHA256 `b4c1cd5a7a8c9316ee66040f06de9e55c05f574cc791eb8f736ad4baa07c1098`.
- `Raw36D104Inherited139`: [run 46376101074](https://github.com/FlareZ123/bb6/actions/runs/46376101074), artifact 15355594262, SHA256 `2170aa22347070ce45f48751bdf0a5cbf2f124c2ccf0bbc0f12b902a1e2bba78`.

Current child attempts (none accepted as of this update):
- Kid01: [run 46371865962](https://github.com/FlareZ123/bb6/actions/runs/46371865962), reuses Inherited167; still compiling.
- Kid10: runs 46372025806 and 46373636062 failed at Inherited135 and Inherited132 respectively. Retry 46374678363 preloaded Inherited157/135/132 and reached Inherited075. Bank075 run 46375911527 was then independently attempted, but its single 8-certificate module exceeded the runner window and was terminated without a Lean diagnostic. It needs finer source partitioning before another retry; do not classify this as a theorem failure.
- Kid04: run 46373945099 reached Inherited143; [retry 46376128334](https://github.com/FlareZ123/bb6/actions/runs/46376128334) preloads all eight accepted banks through Inherited139.
- Kid21: run 46373967135 reached Inherited142; retry 46375138603 preloaded Inherited142 and reached Inherited139. Bank139 is now accepted; [retry 46376283236](https://github.com/FlareZ123/bb6/actions/runs/46376283236) preloads Inherited167/157/135/142/139.
- Kid20: first run 46374024566 reached Inherited142; [retry 46375955023](https://github.com/FlareZ123/bb6/actions/runs/46375955023) preloads the accepted banks through Inherited077.
- Kid07: first run 46374044017 reached Inherited077; [retry 46375961787](https://github.com/FlareZ123/bb6/actions/runs/46375961787) preloads the accepted banks through Inherited077.

The guessed region root `Raw36D104Kid01S00` did not exist in the generated tree (run 46374950901 failed at the source-file existence check, before Lean). Region-root support is present, but use actual module names from child import/compile logs rather than assuming S00.


Once a child run succeeds, pass its run ID along with any relevant bank IDs to later child runs so their dependency-closed OLean objects are reused. The final `Raw36D104Cover.lean` run must merge all 15 successful child IDs: 01,04,05,07,10,11,12,13,14,16,17,20,21,22,23. It freshly compiles and audits the exact root theorem `BB6.Agent18D104Cut.d104_full_cover`; a candidate census, bank proof, or cached object alone does not prove the parent. No D104 parent Cover or global frontier decrement is claimed.

## Focused bank-splitting route (source prepared; not accepted)

The inherited bank `Raw36D104Inherited075` contains certificates M600–M607.
The independent bank run 46375911527 was terminated before its root audit.
Rather than rediscover any certificates, `split_bank_source.py` transforms
the verified original generated-source artifact into eight individual Lean
modules and a thin import wrapper retaining the original module and theorem
names. Each certificate body, machine table and namespace is preserved
byte-for-byte. The original and derived source inventories are separately
hashed. A previous accepted bank can be reused only if its exact root
source still matches and the ordinary compiler validates its full dependency
identities against the new source graph.

Use the existing shared manual profile `raw36-d104` with
`d104_prepare_run_id=46319102770` and
`d104_split_banks=Raw36D104Inherited075`. Target the wrapper, or individual
modules `Raw36D104Inherited075M0600` through
`Raw36D104Inherited075M0607` if a single certificate remains the bottleneck.
The wrapper must freshly report all eight exact `.never` axioms. A child
retry using this wrapper must use the identical split input and source
inventory. Do not mix incompatible objects from the old wrapper and the
new one. No generated source, child Cover, or parent Cover is declared
accepted merely by this transformation.

Kid04 retry 46376128334 has now failed at the Inherited134 dependency
layer with runner shutdown/exit 143 and no reported Lean theorem diagnostic.
Kid01 46371865962 and Kid21 46376283236 also completed as failure; the
retrieval of their logs returned HTTP 404. No child root acceptance is
established by these attempts.

## Remaining research
The former million-step/suffix-language investigation is superseded by the
source-accepted binary-counter proof in `Raw36D104BinaryCounter.lean`. It
defines the exact D104 partial table with only F0 unassigned, proves blank-root
entry into epoch 0 at step 542, and proves a strictly positive transition from
every epoch k to epoch k+1. The invariant is the existential family of epoch
configurations; the six-phase runway and binary counter establish the
induction without a finite simulation cutoff. The transitive Lean 4.36.0-rc2
source compile and printed-axiom audit passed in CI 46310633317.

The last discovery holdout therefore has a source-accepted universal
nonhalting proof. That still does not complete the D104 child or root: the
other 60,103 census candidates and the full canonical audit tree need source
compilation, then all 15 nontrivial E1 children must be assembled through the
existing D112 semantic join architecture and `Raw36D104Cut.cut2100`. No D104
root acceptance or global frontier decrement is claimed.
