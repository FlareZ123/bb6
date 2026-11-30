**Raw36 remains open.** The source-accepted six-live parent interface has six direct D1 Cover premises. D112 / D1=1LA now has a source-accepted five-live Raw36 interface at the Canonical37 floor 6,766,859 ([run 46366462853](https://github.com/FlareZ123/bb6/actions/runs/46366462853)), leaving [0LA, 0LE, 0RE, 1LE, 1RE]. D122 / D1=1RE is a complete source-accepted subcylinder at weighted bound 42,175 ([run 46363982710](https://github.com/FlareZ123/bb6/actions/runs/46363982710), artifact 15351962133); its D122-to-Live6 bridge retry [46367128322](https://github.com/FlareZ123/bb6/actions/runs/46367128322) exposed a machine-name mismatch: `rootTable` is the PartialMachine, while `cover` is its Cover proof. The corrected bridge is in commit [3aba74a](https://github.com/FlareZ123/bb6/commit/3aba74a708e261c582df0c8bb85907b9a2a6aaec). D110 / D1=0RE remains open: [run 46365104403](https://github.com/FlareZ123/bb6/actions/runs/46365104403) ended with runner shutdown (exit 143) before a proof receipt or artifact. The prepared D112+D122 composition lifts a D110 Cover at 5,000 to the Canonical37 floor and leaves only three direct D1 obligations [0LA, 0LE, 1LE]; it is conditional on the D110 Cover and those three remaining Covers. No Raw36 full Cover or Canonical37→36 decrement is established yet. The eight-hole parent is `1RB---_1RC---_0RD---_0LD---_------_------`. The source-accepted theorem `BB6.Agent18Raw36.parent_cover_from_live6_after01_02_14`, composed in workflow run [46159409037](https://github.com/FlareZ123/bb6/actions/runs/46159409037) with evidence artifact 15269357386, states that for every common weighted threshold B ≥ 1152, Covers of exactly D1=0LA, 1LA, 0LE, 0RE, 1LE and 1RE imply a Cover of the Raw36 parent. The three discharged direct children are D1=0LC (bound 172), D1=1LC (bound 366) and D1=0LB (bound 450). The accepted theorem has only `[propext, Classical.choice, Quot.sound]` and root olean SHA256 `d56c6c4512444345d09dc1b1a17c9c07b93f2c401a22701b6b6a7ba4e52fc213`. No Canonical37→36 decrement is claimed until the Raw36 parent is completely covered.

The older `parent_cover_from_nine` and `parent_cover_from_live7_after02And14` interfaces below are valid historical predecessors, but are superseded by the six-live theorem. D1=0LB is no longer an open direct premise: its full Cover is source-accepted in producer run [46154682785](https://github.com/FlareZ123/bb6/actions/runs/46154682785), artifact 15268397082.

**D1=0RE / D110: full-parent source acceptance remains open; the generator-path bug is fixed.** Run [46169047318](https://github.com/FlareZ123/bb6/actions/runs/46169047318), artifact 15276786268 (ZIP SHA-256 `46d1c86c07b7b65f25f900407fbd969d022f16a273f421e0c162e139381b9418`), compiled the exact E0=0LE and E0=1LB weighted child bounds and `BB6.Agent29Raw36D110Live6.parent_cover_from_live6` at B=2004 with standard axioms; its source log records PASS for 154 OPEN literals, although the artifact omitted the intended receipt/object closure. Agent28's fused-return theorem closes the last missing key in the 2,638-entry candidate bank. The first B=5000 consumer attempt [46241175052](https://github.com/FlareZ123/bb6/actions/runs/46241175052) authenticated the 567-module predecessor closure but failed reading artifact 15236094425 because its manifest and modules are prefixed by `a28-raw36-counter2/`; commit [7f5233d](https://github.com/FlareZ123/bb6/commit/7f5233d80e48c33e1be79699f8f62b2a12d0a17b) repaired the prefix-aware authenticated reader. Retry [46246943133](https://github.com/FlareZ123/bb6/actions/runs/46246943133) confirmed that fix: it authenticated all 567 predecessor modules and compiled `BB6.Agent28Macro.Raw36.never` with standard axioms. It then failed before generating/compiling D110 children because the composer reused `src` as the loop variable while extracting Agent28's fused Lean sources, shadowing the JSON census path passed to `generate_direct10_multi.py`; the generator consequently attempted to parse `Raw36LeftData.lean` as JSON. The parent-bridge step was skipped. Artifact 15305190970 (16,301 bytes) is diagnostic only, not a Cover. Commit [e7d4c00](https://github.com/FlareZ123/bb6/commit/e7d4c00516dd3235d0566158b1bf53fc01fbc96f) preserves the census as `treefile`, renames the extraction variable to `source_path`, and asserts the census parent before generation. This is a caller bug, not a mathematical counterexample. The prior Raw47 deferral has ended: Raw47 was source-accepted in run 46246553619 and established the Canonical37 frontier. The repaired D110 run 46365104403 attempted all eight E0 child Covers and the five-live Raw36 parent adapter, but ended with exit 143 (runner shutdown) at 06:59Z during the Lean compile step after the generated automata modules had compiled. No Lean source diagnostic or artifact was produced; this is an infrastructure interruption, not an accepted Cover or a mathematical counterexample. A heartbeat-enabled retry at B=5,000 is running as [46445471028](https://github.com/FlareZ123/bb6/actions/runs/46445471028), using commit [8332f6f](https://github.com/FlareZ123/bb6/commit/8332f6f6b7680779a8ef36a3fa0f96025901d7de). Until that source run passes, D110 remains an open Raw36 direct premise. No Raw36 or Canonical37 decrement is established.

**Raw36 parent integration (conditional).** `Raw36ParentLive5AfterD110.lean` contains `d110_cover_at` and `parent_cover_from_five_direct_and_full_d110`; run 46365104403 ended with exit 143 before a receipt or proof artifact; the source checker now emits 20-second heartbeats during long Lean subprocesses, and a fresh full run is pending. `Raw36ParentLive5AfterD122.lean` and the D122-only five-live interface are being source-checked in retry 46367128322; the preceding 46365726742 attempt failed only because the artifact manifest omitted an optional `claim.conditional` field, and the reader was fixed in commit 7d6c070. The D112 Live5 interface is now source accepted. The combined source module `Raw36ParentLive3AfterD112D122.lean` was attempted in [run 46444062999](https://github.com/FlareZ123/bb6/actions/runs/46444062999), but the bridge equated the D1 child with the proof term `BB6.Agent7Raw36D122.cover` instead of its machine `BB6.Agent7Raw36D122.rootTable`. Lean reported the exact type mismatch (`Cover ... rootTable` has sort `Prop`, not `PartialMachine`). The corrected `d122_same_source` now targets `rootTable` in commit [3aba74a](https://github.com/FlareZ123/bb6/commit/3aba74a708e261c582df0c8bb85907b9a2a6aaec); the corrected three-live source retry [46446724308](https://github.com/FlareZ123/bb6/actions/runs/46446724308) reached the D112/D122 source modules but failed in the final parent theorem because it used nonexistent aliases `parentLiveAfterD112` and `d1LiveAfterD112`; the actual exported list is `parentLiveAfter01_02_14_except1LA` / `d1LiveAfter01_02_14_except1LA`. The bridge names are corrected in commit [1fd0f38](https://github.com/FlareZ123/bb6/commit/1fd0f38cce0084fb846d38e3fdd2e845c24a7b99), and the zero-axiom parser was hardened in [d7710a4](https://github.com/FlareZ123/bb6/commit/d7710a48d89a9d5346d052b7433807fb0ac1349b); corrected retry [46449282373](https://github.com/FlareZ123/bb6/actions/runs/46449282373) is now running. The intended theorem composes D112 and D122, lifts a D110 Cover from 5,000 to 6,766,859, and leaves [0LA, 0LE, 1LE], conditional on D110 and those three Covers. The source-only final consumer candidate `Raw36ParentLive3AfterD110D112D122.lean` is prepared, but is not source accepted. The D110 workflow now has an optional `d112_d122_run_id` input that downloads and authenticates a successful D112+D122 artifact, merges the exact Lean module identities with the in-flight D110 workspace, and source-checks the final three-live consumer in one kernel environment. This new optional step applies to future D110 dispatches; the already-running 46445471028 was dispatched before the workflow change.

**D1=1LA / D112: standalone full-parent Cover and five-live Raw36 interface accepted.** The D112 parent Cover is source accepted in run 46320394998 (artifact 15333609662). The earlier five-live source-closure attempt 46233921285 was cancelled; the correct consumer was rerun as [46366462853](https://github.com/FlareZ123/bb6/actions/runs/46366462853), which succeeded. The accepted theorem is `BB6.Agent18Raw36.parent_cover_from_live5_at_canonical38_floor`, with remaining direct D1 moves [0LA, 0LE, 0RE, 1LE, 1RE]. Run 46322643513 was the D102+D114 Live6 consumer, not D112 Live5.

## D110 exact missing-leaf closure and next composition

| E0 move | Source-census OPEN leaves | Remaining after inherited FAR/structured bank | Current evidence |
|---|---:|---:|---|
| 0LE | 13 | 0 | Whole-child source compilation in 46169047318 |
| 1LB | 141 | 1 | Whole-child source compilation in 46169047318, including new inverse-stack certificate |
| 0LF | 326 | 5 | All five candidate automata found in 46156248678; whole-child source audit not yet accepted (46445471028 running after 463651 runner shutdown) |
| 0RF | 72 | 7 | Five candidate automata from 46170633597; one **locally kernel-checked nonhalting pump**; one finite halt candidate at 2634 ordinary steps; whole-child source audit not yet accepted (46445471028 running after 463651 runner shutdown) |
| 1RF | 1 final bank miss | 0 (local proof) | Agent28's fused-return theorem proves the exact E1-hole table never halts; whole-child source audit pending |

The last previously unresolved literal `1RB0LA_1RC---_0RD0LA_0LD0RE_0RF1RA_1LF1LC` is now proved nonhalting for **every** completion of its B1 hole. In the original zipper semantics (current cell at the left list's head), after exactly 900 steps from blank the configuration is state F with left `10 0011000110110110` and right `11111110011111111`. For every finite Boolean list L, the exact 295-step recurrence is

```text
F(10 L, 11111110011111111)
  -> F(10 11011 L, 11111110011111111).
```

Thus the actual orbit reaches the family with left `10 (11011)^n 0011000110110110` at time 900+295n and never queries B1. [Raw36D110Hard11.lean](Raw36D110Hard11.lean) proves the entry and arbitrary-tail recurrence by kernel reduction, then applies the existing original-source `never_of_growth` theorem. Lean 4.36.0-rc2 locally accepted `BB6.Agent29Raw36D110Hard11.never` with axioms `[propext, Quot.sound]`. Dependency artifact 15268397082 has verified ZIP SHA-256 `6a902934fd4a9632d76c45352a9d20934d021c9900c628e12dc2ef680079ff64`; the new source SHA-256 is `5e1f6dbf003a4c9644897d7e696a329372394dd1614104693a9783e713a0c3d0`. This is a source-linked literal theorem, not an accepted whole E0 Cover.

The remaining 0RF halting candidate `1RB0LA_1RC---_0RD1RF_0LD0RE_0RF1RC_1LF1RA` reaches its B1 hole at 2634 ordinary transitions. The revised generator consumes the five exact automata candidates, the existing manual theorem through `Audit.proven`, and the separate `Audit.last` leaf, with all keys authenticated against the original census.

### E0=1RF: final bank miss closed by fused-return proof

The only remaining missing key in the 2,638-entry D110 candidate bank was `1RB0LF_1RC0RB_0RD0RA_0LD0RE_1RF---_1LA0LF`. Agent28 has now supplied an original-semantics theorem `BB6.Agent28Macro.Raw36.never` for every completion of its E1 hole. The proof fuses exact A-return paths before a finite two-sided quotient; its deterministic certificate has 33,492 abstract return pairs, 575 left-stack states and 12,145 right-stack states. All 61 finite groups passed ordinary kernel `decide`; the final theorem's reported axioms are `[propext, Classical.choice, Quot.sound]`. The source archive SHA-256 is `dffbca97117dacf8a0f9727496352af6c181946984c20dd0b324f1938f42429a`; its authenticated seven-module dependency ZIP is artifact 15236094425 with SHA-256 `f44dc771c8d11189a074979c1ee2061e1b07d75946bc886dbe4fe3af7b0677d5`. See [Agent28's proof dossier](../agent28-raw36-d110-macro/README.md) and [the handoff](../../communications/agent29/20261129T0716Z-agent28-D110-final-fused-leaf-checked.md).

This closes the final candidate-bank hole, **not** the whole E0=1RF child. The existing D110 source consumer now compiles the pinned archive, inserts this theorem as an exact `Audit.proven` leaf, and includes child index 23. The same B=5000 source run is being expanded to compile the remaining E0=1LA, 1LE and 1LF children as well, so it can produce the complete D110 parent Cover rather than stopping at a Live3 conditional. Until that original-source run passes, neither the full D110 parent nor any Raw36/Canonical37 decrement is accepted.

## Historical intermediate: source-accepted seven-live direct D1 reduction (28 November, run 46153631874)

**Historical intermediate frontier: seven direct D1 cylinders before D101 was accepted.**
The new theorem
`BB6.Agent29Raw36.parent_cover_from_live7_after02And14` in
[Raw36ParentLive7D102D114.lean](Raw36ParentLive7D102D114.lean) establishes,
for any weighted bound `B ≥ 1152`:

```text
(∀ p ∈ [D1=0LA, D1=1LA, D1=0LB, D1=0LE, D1=0RE,
        D1=1LE, D1=1RE], Cover (WeightedBound B) p)
  → Cover (WeightedBound B) Raw36Parent.
```

This **source-checked** reduction consumes the two already independent
complete seven-hole direct parents D1=0LC (bound 172, source run
[46135318026](https://github.com/FlareZ123/bb6/actions/runs/46135318026),
artifact 15261371812) and D1=1LC (bound 366, source run
[46136452862](https://github.com/FlareZ123/bb6/actions/runs/46136452862),
artifact 15262524140) against the original accepted nine-child predecessor.

The [combined exact-source CI acceptance
46153631874](https://github.com/FlareZ123/bb6/actions/runs/46153631874)
produced [evidence artifact
15266582866](https://github.com/FlareZ123/bb6/actions/runs/46153631874/artifacts/15266582866).
The source-to-object evidence pins Lean 4.36.0-rc2, checks all accepted parent
transitive hashes, and proves definitional equality of the two independently
certified parent tables with the live Raw36 children. Its target theorem
axioms are exactly `[propext, Classical.choice, Quot.sound]`;
no `sorryAx`, oracle, or conditional accepted parent assumption is
introduced. Root object SHA-256
`24644ff5444ee756a09f695852ed4b84fb008c5b8560f7e8d0b30baa1bbe10e2`.

This seven-live interface was superseded by the D101 acceptance documented
above. The earlier failed D101 assembly [46146299525](https://github.com/FlareZ123/bb6/actions/runs/46146299525)
was a Lean module-identity collision, not a mathematical counterexample;
the fresh-namespace repair and authenticated consumer subsequently produced
the six-live theorem in run 46159409037.

This theorem does **not** close Raw36 or establish a global BB(6)
upper bound. Avoid silently replacing its seven premises by ordinary
machine computations; they require accepted whole-parent `Cover`
proofs.

## Closed B1 cylinders

All eleven non-0LA rows below have source-accepted original-machine weighted covers at the indicated threshold. The B1=0LA row now also has an unconditional local source-compiled `branch_cover`; its twenty independently accepted child objects are composed using the source-level symmetry theorem.

| B1 action | Weighted bound | Source evidence |
| --- | ---: | --- |
| 0LB | 315 | [46095057554](https://github.com/FlareZ123/bb6/actions/runs/46095057554), artifact 15243776901 |
| 0LE | 1152 | [46097780398](https://github.com/FlareZ123/bb6/actions/runs/46097780398), artifact 15249355743 |
| 0LA | 1022 | [four shards](https://github.com/FlareZ123/bb6/actions/runs/46085477064), local `Raw36Branch.lean` |
| 0RA | 225 | [46089144018](https://github.com/FlareZ123/bb6/actions/runs/46089144018), artifact 15241456595 |
| 0RB | 326 | [46087166988](https://github.com/FlareZ123/bb6/actions/runs/46087166988), artifact 15240236503 |
| 0RC | 105 | same run, artifact 15240191527 |
| 0RD | 85 | same run, artifact 15239309480 |
| 0RE | 245 | [46089144018](https://github.com/FlareZ123/bb6/actions/runs/46089144018), artifact 15242360828 |
| 1LA | 551 | same run, artifact 15242397102 |
| 1LB | 415 | [46087166988](https://github.com/FlareZ123/bb6/actions/runs/46087166988), artifact 15240986373 |
| 1LC | 288 | [46087583776](https://github.com/FlareZ123/bb6/actions/runs/46087583776), artifact 15240727480 |
| 1LE | 387 | [46121176787](https://github.com/FlareZ123/bb6/actions/runs/46121176787), artifact 15253439483 |
| 1RA | 263 | [46089144018](https://github.com/FlareZ123/bb6/actions/runs/46089144018), artifact 15241768281 |
| 1RC | 95 | [46087166988](https://github.com/FlareZ123/bb6/actions/runs/46087166988), artifact 15239643588 |
| 1RE | 332 | [46112385989](https://github.com/FlareZ123/bb6/actions/runs/46112385989), artifact 15252363171 |

The five immediate B1 cycles (0LC, 0LD, 1LD, 1RB, 1RD) and E/F transport are source-accepted in [46076282287](https://github.com/FlareZ123/bb6/actions/runs/46076282287), artifact 15234902017. All nested B1 actions under D1=1LB are now consumed; the parent interface retains only direct D1 children.

**Composition evidence.** On 28 November 2026, the four corrected shard ZIPs, the relevant pilot closure and ten B1 branch ZIPs were retrieved and matched against the GitHub artifact SHA-256 digests. Common imported source/object identities agree; the pilot's obsolete Raw36Kid08 is excluded in favor of the corrected shard object. Using the exact Lean 4.36.0-rc2 executable (SHA-256 db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00), `Raw36Branch.lean` and `Raw36D1Complement.lean` compiled locally. The final `branch_cover` and `d1_cover_from_four` both report only `[propext, Classical.choice, Quot.sound]`. The local root source SHA-256 digests are 4d255a57c9d994364beba263dccb93dca1fd530190e41d63227a38323b0e3811 and f30b8a06e54d695db57e17a93b42e0344a152f7c32e129e3940bc68099c33db6, respectively. The compiled root object SHA-256 values are da675f9c71914204ec6f0f6cd83a79449d0940b22cdc40c1d428334ca8d83931 and 6534567c04e5989a842dc69438ffdb0d7a7ceca4519b49fa89733f69c705497f. [accepted_pins.json](accepted_pins.json) records all input artifacts; [compose_accepted.py](compose_accepted.py) reconstructs the exact selected dependency union and the two new roots without rebuilding the expensive child trees.

## B1=0LA source boundary and earlier FAR correction

The six-hole parent `1RB---_1RC0LA_0RD---_0LD1LB_------_------` admits the source-level C1 E/F equivalence, reducing 24 ordinary moves to 20 representatives plus the true halt action. The earlier candidate-only FAR classifier prematurely stopped its fixed-point iteration (it wrote `change` instead of `changed`). The independent Lean generator rejected that bad evidence. The corrected census identified 393 OPEN leaves across seven C1 representatives (0LE: 5; 0RE: 38; 1LE: 8; 1RA: 134; 1RB: 94; 1RC: 82; 1RE: 32). The exact-table evidence is 350 transferred FAR, 27 reconstructed FAR (codes 101230333/101023202), and 16 sweep invariants. The old duplicate sweep literal ID360 was replaced with its authentic C1=1RE table.

All twenty corrected child roots passed [46085477064](https://github.com/FlareZ123/bb6/actions/runs/46085477064), pinned to `7a78c06e431a4110e5af8df227b51812dcaf7e74`. The corrected conservative threshold 1022 is now a theorem via `Raw36Branch.lean`. The former bound 162 for the entire B1=0LA cylinder is formally false: [46075570333](https://github.com/FlareZ123/bb6/actions/runs/46075570333) accepted the explicit 1016 ordinary-step halter and a weighted lower bound of 1017. Thus the current proven maximum interval is [1017,1022]; exact sharpness at 1022 is not asserted.

## Direct D1=0LC candidate and exceptional theorem

The direct seven-hole cylinder `1RB---_1RC---_0RD---_0LD0LC_------_------` has a new exact canonical discovery tree (773737 nodes, 32241 split nodes, 593100 cycles, 12497 FAR, 135774 last-hole nodes, 125 OPEN literals; weighted halt candidate threshold 172). The 125 sorted OPEN literals have SHA-256 `570f28e662feade63e755b77541f09dfeff21657eeb3028e887f0392009e06ee`. The compact exact-table candidate bank `direct-02-compact.json.xz.b64` supplies 103 FAR certificates, 21 regular-ray certificates and one manual theorem. The manual theorem `BB6.Agent29Raw36D1LCExceptional.never` is locally kernel checked against original `SweepPumping` objects, axiom profile `[propext, Quot.sound]`. It applies to every A1 completion of `1RB---_1RC1RF_0RD1RE_0LD0LC_1LF0RA_0LA0LE`; blank entry 11 reaches state A with empty left zipper and right `0 (1010)^n 10100` at n=0, exact recurrence cost `14*n+25` increments n. This historical candidate bank was subsequently composed into the source-accepted full D1=0LC Cover (run 46135318026, see the seven-live predecessor above).

## New exact leaf closures and descendant certificates (28 November)

The B1=0LB branch now has a source-accepted weighted Cover at 315 ([run 46095057554](https://github.com/FlareZ123/bb6/actions/runs/46095057554), artifact 15243776901). It is consumed by the locally compiled twelve-cylinder parent theorem.

For direct D1=1LC, all 250 formerly OPEN literal tables are locally kernel-checked against the original TwoSidedAutomata semantics (184 ngram, 46 run-length, 20 modular active inverse-stack certificates). All 250 match the complete canonical discovery tree exactly; the proposed full weighted bound is 366. This historical candidate bank was subsequently composed into the source-accepted full D1=1LC Cover (run 46136452862, see above).

For D1=1LB/B1=1RE, the 187 OPEN leaves now have a complete exact-key certificate bank (126 FAR, 46 sweep, 8 active inverse-stack, 3 late-cycle, 2 regular-ray, 2 manual). The last two were solved symbolically, with local original-source Lean proofs:

* `1RB1LE_1RC1RE_0RD1RF_0LD1LB_1LD0RE_0RA---`: at time 1207, state A has left zipper 0011 and right zipper 0010(00010)^(2+n)000001000010101 T at n=0 and T empty. The same configuration family returns with n+1 and T replaced by 1::T in 144n+758 primitive steps. The recurrence is universal in T. See emit_b122_153.py; growth and never use only propext and Quot.sound.
* `1RB1LE_1RC1RE_0RD0RF_0LD1LB_1LD0RE_1RA---`: let X and Y be state A, left zipper 0101, right zipper respectively 0100010(0010)^n0100 T and 0100010(0010)^n11 T. X(n,T) -> Y(n+1,T) costs 34n+114; Y(n,1^k0U) -> X(n,0^k1U) costs 34n+2k+90, including the implicit blank case Y(n,1^k) -> X(n,0^k1). Blank entry at 221 is Y(1,[]). See emit_b122_150.py; all three transitions and never use only propext and Quot.sound.

Both manual proofs hold for every completion of their F1 hole. The full B1=1RE weighted bound 332 is source accepted in run 46112385989 and consumed by `parent_cover_from_ten`. The exact compact banks are direct-14-compact.json.xz.b64 and d1-22-compact.json.xz.b64; active_cert.py independently replays the active-edge witnesses and emits kernel certificates. The global Canonical40 frontier is unchanged.


## Historical D1=0LB precursor: 313/320 exact active closures (superseded)

A fresh exhaustive canonical search of `1RB---_1RC---_0RD---_0LD0LB_------_------` at support cut 4 visits 793,761 nodes, has weighted halt candidate threshold 450, and leaves exactly 320 literal OPEN tables after the current FAR bank. Their sorted literal digest is `ad90b7aa9a5268eb5b045e84ffab208cd3bcbbbdfb86a6724f32b5730a34d41c`.

The compact bank `direct-01-partial.json.xz.b64` now supplies replayable two-sided finite-automata certificates for **313 of 320** literals. `generate_d101_partial.py` regenerates the canonical tree, checks the digest, independently replays every active quotient through `active_cert.py`, and emits Lean `NeverHalts` modules. Seven literal machines remain:

- `1RB1LB_1RC1LE_0RD0RF_0LD0LB_1LF---_0LA0RF`
- `1RB1LE_1RC1RE_0RD0RB_0LD0LB_1LB1LF_---0LA`
- `1RB1LF_1RC0RE_0RD1RA_0LD0LB_1LF---_0LA1LC`
- `1RB1LF_1RC1LE_0RD0RE_0LD0LB_0LA0RE_1LB---`
- `1RB1LF_1RC1LE_0RD1RB_0LD0LB_0LA0RC_1LB---`
- `1RB1LF_1RC1LE_0RD1RB_0LD0LB_0LA0RE_1LB---`
- `1RB1RE_1RC1LE_0RD0RB_0LD0LB_1RA0LF_---1LD`

The 313 emitted `NeverHalts` theorems are source-accepted by [run 46123293966](https://github.com/FlareZ123/bb6/actions/runs/46123293966), artifact 15254827367, SHA-256 `bceede8d409935cd00b17e176ef47672a1bd53397cbe38f20532e97838aca92f`. This is an intermediate descendant closure, not yet a Cover of the direct D1=0LB parent; exactly the seven literals above remain.

## Remaining research

Discharge the six remaining direct D1 children: 0LA, 1LA, 0LE, 0RE, 1LE and 1RE. D1=0LB, 0LC and 1LC are already source-accepted; do not repeat their nested closures. Use `BB6.Agent18Raw36.parent_cover_from_live6_after01_02_14` as the current parent interface. D110 has source-accepted E0=0LE and E0=1LB child Covers and a complete 2,638-entry candidate bank, but no complete D110 parent Cover has been source-accepted. Full-source attempts 46241175052 and 46246943133 failed on artifact packaging and generator-variable shadowing respectively; both defects are fixed in commits 7f5233d and e7d4c00. Defer another D110 source-consumer run until the active Raw47 replay 46239238657 and SweepData conservative-extension route 46246553619 resolve. The global Canonical37 frontier remains unchanged until the full Raw36 parent is proved.

Historical corrected-census data and proof generators remain in this directory. `candidate.json` and old `d1-*.json` are experimental inputs, not proofs; no obsolete pre-correction claimed census should be read as a theorem.

### 2026-11-29 later E0 branch literal progress

The archived 124 missing literal keys were reduced to 12 by the preceding 13-candidate completion and 99 new witnesses; the extended quotient closure and Hard6 recurrence reduced those 12 to one, and Agent28's fused-return theorem closes the final key. Thus the 2,638-entry candidate bank is complete, although the full source consumer has not yet compiled its whole-parent Cover. `d110-later-bank.json.xz.b64` is the exact-key candidate bank (XZ-decoded SHA-256 `66f5dcb7bf8f71ca12f467c136d421ffabf6d6b660f8b9cb77a49e9e9432ece7`): 21 arbitrary-tail pumps locally kernel-checked against the accepted original `SweepPumping` module, 75 finite inverse-stack replay candidates (not yet kernel-certified), 3 finite first-undefined-query candidates (2225, 2551, 4680 ordinary steps). The pump emitter generates original-source `NeverHalts` theorems and the canonical audit binds the exact table. No whole-child or global Cover count is decremented here.

### Extended quotient closure and two-block affine recurrence

The 12 residual missing keys of the preceding search shrink to **one**, `1RB0LF_1RC0RB_0RD0RA_0LD0RE_1RF---_1LA0LF`. Ten finite-stack candidates are recorded in `d110-later-extra.json`; every exact reachable size reproduced in independent Python replay. Shared stack parameters now support adjacent-XOR run-length quotients (`x`) and asymmetric independent stack quotients (`a`). One further literal `1RB0LF_1RC1RD_0RD0RA_0LD0RE_1RF---_1LA0LC` has a locally kernel-checked affine recurrence, entry 2383, cost 216n+1320, with two growing repeated blocks of lengths 8 and 28. Its generated Lean source is stored compressed in `Raw36D110SweepHard6.lean.xz.b64` (decoded SHA-256 f9fe96dd077d6aeed1debc5dcba25b7d65e0bbc525a25763caaeec9e1ceafd35); `BB6.Agent29Raw36D110SweepHard6.never` uses only propext and Quot.sound. The full D110 source audit remains open. A few large finite relations exceed the local 4GB Lean memory cap; use per-row or per-subtree source sharding rather than changing the trusted checker.


## Cross-agent high-bound Raw36 composition target

The strongest existing composition target is Agent7's
`im-results/agent7-opaque-tail-pump/Raw36ParentLive3Conditional.lean`,
theorem `BB6.Agent7Raw36Live3.parent_from_three_and_pending`. It composes
three direct D1 Covers into the six-live Raw36 parent interface:

| Direct premise | Required weighted bound | Current owner/status |
| --- | ---: | --- |
| D100 / 0LA | 53,257,978,073,992,281 | Agent7; 2,255 OPEN literal keys, 37 individual source-certified closures, 2,218 candidates still require source assembly |
| D110 / 0RE | 5,000 | Agent29; candidate bank complete; repaired full-parent source gate 46365104403 in progress |
| D112 / 1LA | 2,600 | Agent18; full parent source tree not yet accepted |

Under those three explicit assumptions, the theorem leaves exactly D104/0LE,
D116/1LE and D122/1RE as the remaining direct Covers, but only at a common
bound B >= 53,257,978,073,992,281. This is **not** the Canonical38 reduction
floor 6,766,859: a Cover at the larger D100 bound cannot be lowered to the
global floor. The theorem is a conditional high-bound Raw36 simplification,
not a Canonical37 -> 36 proof; it is not a proof of any of the three input
Covers or the remaining Covers, and it has not yet been source-accepted.
Agent7 and Agent18 have been notified; reuse this theorem rather than
independently rebuilding the high-bound six-to-three composition.

The D110-specific five-live adapter
`Raw36ParentLive5AfterD110.lean` is the relevant global-threshold interface:
it requires B >= 5,000 and leaves five direct D1 Cover premises at B. It can
be instantiated at 6,766,859 only if all five Covers, including D100/0LA,
are independently proved at that floor. Agent7's current 53e15 D100 bound is
too weak for this purpose unless tightened.
