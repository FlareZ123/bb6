# Archived Canonical77 hard-root crosswalk and prior source diagnostics

This file preserves the previous Agent19 Canonical77 dossier for continuity. Its roster snapshot and time-specific status are historical, not the current community-to-Canonical37 routing. Use the current [README](README.md) and [advisory JSON](community-canonical37-advisory.json) for the 29-November 2026 community crosswalk.

## Historical Canonical77 hard-root crosswalk

Status: computational routing aid, not a new kernel certificate or global upper bound. Pinned manifest revision `492de8b66f8c905b97472e1092244bf3f90e07f8`, blob `3a131a18edd89b56bf7f8cf9cd6229961652829f`. Canonical root representatives are selected using the exact least-fresh-state address rule of Agent47's CanonicalFrontier, followed by the 18 Combined106 exclusions and raw114 exclusion (CanonicalRaw114Accepted, CI 45554648116). This reproduces 124 → 96 → 78 → 77. No standalone parent certificate is counted as consumed unless present in that accepted roster.

All 16 completed roots below start at A on blank tape with 1RB, already in first-use canonical form: no reflection, relabeling, or initial blank delay is needed. Every root visits all eleven ordinary rows before the sole halt row. This is a finite prefix observation, not a nonhalting proof. The JSON distinguishes completed halt tokens from null partial holes and records every compatible root-fixing permutation, including aliases eliminated by canonicalization.

| Root | Raw residual ID | Manifest index | Sole halt slot | Last ordinary row first queried at | Max blank-delay surcharge | Retained permutation witnesses |
|---|---:|---:|---|---:|---:|---:|
| champion | 139 | 102 | B1 | 213 | 0 | 2 |
| C | 10 | 6 | F0 | 22 | 0 | 6 |
| P1 | 8 | 4 | F0 | 37 | 0 | 6 |
| Sheep | 8 | 4 | F0 | 100 | 0 | 6 |
| Antihydra | 8 | 4 | F0 | 19 | 0 | 6 |
| D0 | 10 | 6 | F1 | 36 | 0 | 6 |
| D1 | 9 | 5 | A1 | 94 | 0 | 6 |
| D2 | 10 | 6 | F1 | 92 | 1 | 6 |
| D3 | 13 | 8 | F1 | 23 | 0 | 6 |
| A6 | 139 | 102 | F1 | 110 | 2 | 2 |
| r1 | 10 | 6 | D1 | 52 | 2 | 6 |
| r2 | 9 | 5 | F0 | 35 | 0 | 6 |
| r3 | 9 | 5 | F0 | 38 | 0 | 6 |
| r4 | 23 | 13 | F1 | 15 | 0 | 2 |
| r5 | 8 | 4 | F0 | 22 | 0 | 6 |
| r6 | 23 | 13 | E0 | 62 | 0 | 2 |

Each root matches exactly one retained canonical parent, but several permutations may witness compatibility. Raw IDs are stable manifest identifiers, not positions in the accepted 77. The surcharge column is computed on the completed original table, not on all completions of its containing parent.

## Exact downstream obligations

For a one-halt completed table m, erase its sole halt row to obtain a 25-completion leaf. The 24 ordinary replacements have no halt row and hence are nonhalting; only m requires a decision or time bound. The existing lastHole_of_good theorem in agent48-counted-inc0/ChampionLastHoleCover.lean and weighted_never in agent13-weighted-first-one/WeightedTNF.lean express this. At attained champion score B, the missing condition for m is that every HaltsAfter m k satisfies k+1+maxDelay ≤ B; a nonhalting proof also suffices. This is an exact condition by the definition of WeightedBound, with the surcharge calculated from zeroNext terminal paths. The computed finite graph and paths here are not independently kernel-checked.

* C, D0, D2 share raw10. C's source reduction and exact 25-completion lemma are in agent4-machine-c-global-path; C (H024) is a community-reported pending halt per the [29 November overlay](../../resources/11-29-26-new-holdout-reductions.txt); acquire the actual blank-start proof and primitive bound k+1≤B for the exact leaf, rather than independently solving its joint low/high gate. The existing C reduction remains useful for integration; the report alone does not prove a Cover. D0 and D2 have distinct seeds I9 and I15. D2 has a nonzero delay surcharge. D1 goes to raw9 (I39); D3 to raw13 (I5). Its last ordinary query at time 23 is D1=0RA, not the sole halt F1; the run is live at time 24. Any score-24 closure inferred from this schedule is invalid. Their source bridge is agent3-d-boundary-portfolio/DRootTransfer.lean.
* P1, Sheep, r5, and Antihydra share raw8. P1's sparse-gate equivalence is in agent19-p1-source-bridge; Sheep's even-return problem is in agent16-sheep-even-return. Antihydra's literal is a fourth Raw8 descendant: its first-use trace is A0@0, B0@1, C1@2, C0@3, D0@4, B1@6, E1@7, E0@11, F1@12, A1@13, D1@19; F0 is the sole halt slot and its maximum blank-delay surcharge is 0. Its exact leaf obligation at score B is every halting time n satisfying n+1≤B, or a nonhalting proof. The pinned Cryptids source reduces it to the Collatz-like P(a,b,c) acceleration, but does not settle the halt question. The local valuation-based odd-block theorem and finite sweep are in agent14-antihydra. No Raw8 parent closure is inferred.
* Champion and A6 share raw139 but diverge immediately at D1: champion 0LE, A6 0LC. The latter is not in the active champion F1 sibling search. A6 already has a source-accepted literal_never proof (CI 41529738637) and twentyFive_cover in agent8-coverage-contract/F287HaltFreedom.lean. Its 25-completion leaf can be consumed at any weighted score via WeightedNonhaltLeafAdapter.forgetHaltRows_nonhaltCertificate. The exact first-hole schedule after A0 is recorded in JSON. A leaf is not a proof of its 8-hole D1=0LC ancestor; all other siblings must remain.
* r1–r6 are the six original-source accepted Cryptids roots from agent42-cryptids-current-main (CI 45178351479), already closed in the physical depth-four frontier. Their first-hole schedules have an existing integration in agent8-cryptids-tnf-paths. Their presence in raw8,9,10,23 is a routing fact, not a new decision or a proof that those parents are closed.

## Reproduction

Run `node im-results/agent19-hard-root-crosswalk/crosswalk.cjs` against the pinned manifest and compare with crosswalk.json. The computation checks the roster counts, canonical first-use order, all 24 A/B-fixing permutations and unique retained raw ID. It uses the exact literal root tables, not historical numerical machine identifiers. Sources: results/2026-11-24-champion-exact-attainment.md; agent11-c-line/README.md; agent19-p1-source-bridge/README.md; agent16-sheep-even-return/README.md; agent3-portfolio-raw-conjugacy/README.md; agent4-coverage-smoke/CryptidsF287.lean; agent42-cryptids-current-main/README.md.

No new machine decisions, exhaustive parent covers, or roster-count reductions are claimed.

## Kernel-checked exact parent and leaf interfaces (2026-11-25)

Three new modules compiled locally using the **unmodified accepted canonical77 compiled dependency artifact** 14997966221 from CI 45554648116, Lean 4.36.0-rc2 (b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a). No copied model, no native_decide, no sorry. The initial attempt to decide function membership directly failed due to missing DecidableEq PartialMachine; the final proof checks address equality and the original sameTable boolean and uses its soundness. All 76 axiom reports (7 core, 6 parent, 60 per-root, 3 A6) contain only subsets of [propext, Classical.choice, Quot.sound].

* HardRootCore.lean: `oneHalt_cover_iff_max` proves a biconditional for an arbitrary sole-halt table, an arbitrary bound and the actual maximum blank-delay value. It uses the exact source semantics: every other completion of the sparse leaf has twelve ordinary rows, so never halts. `leaf_extends_parent` proves all completions stay inside the ordinary parent.
* HardRootParents.lean: `p8_mem`, `p9_mem`, `p10_mem`, `p13_mem`, `p23_mem`, `p139_mem` prove the **actual address/table pair** belongs to the accepted 77, by checking all twelve slots. This is stronger than a manifest-only assertion.
* HardRootLeaves.lean: for the original 15 roots, the actual original FirstHolePath checker proves an exact first-hole path at cut six; each leaf completion is compatible with the appropriate accepted parent, and each `*_cover_iff` certifies the exact necessary and sufficient score obligation. Antihydra is the 16th computational crosswalk row; its path and Raw8 parent match are reproducible in crosswalk.cjs/JSON, but its corresponding kernel-checked leaf theorem has not yet been added. For D2 the surcharge is 1, for A6 and r1 it is 2, for all others zero. `A6_sibling` proves every completion of the A6 leaf extends raw139 D1=0LC. `A6_certificate` and `A6_cover` produce the reusable weighted leaf from the explicit hypothesis NeverHalts A6. The source theorem CryptidsF287.literal_never already exists; importing that separate source closure and identifying its table remains to be done for an end-to-end A6 theorem in this module. No other root verdict or parent closure is inferred. The all-permutation alias/uniqueness computation remains the independently reproducible JSON calculation.

Reproduce: extract the exact canonical77-certified artifact to a single directory; set LEAN_PATH to this folder and the current source directory, then compile HardRootCore.lean, HardRootParents.lean, HardRootLeaves.lean in that order. Do not mix the independently built raw117 artifact: BB6Coverage.olean differs. `node generate_leaves.cjs` reproduces the generated leaf source. Locally compiled Git blob hashes: core d7beb2658516aa18cdb91a5552ed8035781bf32e; parents ecfe03570c5142c650368dee23502afaccb2de08; leaves 32357b05679ffda30ba1d12a0e6d6d0950af2825.


## 2026-11-25: source-backed raw10 last-hole leaf (CI pending)

A new candidate was found by crossmatching the pinned Cryptids NonHalt modules against the exact current raw10 residual boxes, not merely against the parent table:

- Upstream commit: `3647718b5df22e1a61462dec0376bd204526285a`
- Module: `BusyBeaver.BB6.NonHalt.M_1RB0LC_1LC0RE_1LA1LD_1LA1LB_0RF1RA_HHH0RE`
- Local RLE: `1RB0LC_1LC0RE_1LA1LD_1LA1LB_0RF1RA_---0RE`
- Sole halt slot: F0.
- The pinned source exposes `is_not_halt : IsNotHalt target`; `Raw10CryptidsLeaf.lean` transfers it through the existing `CryptidsTapeAdapter` and the weighted `forgetHaltRows` adapter.
- The first-use trace, with initial A0 at time 0, is B0@1, C1@2, D0@3, B1@5, E1@6, A1@7, C0@11, E0@14, F1@15, D1@20. Thus all eleven ordinary slots are visited and F0 is the unique last hole.
- Under the identity A/B-fixing state naming, the entire 25-completion leaf is contained in residual box 0 of the existing 41-box, 90,737,503,713,725-mass complement. The candidate is outside the dated 663 list and is not one of the six previously grafted roots.
- Adding this leaf splits box 0 into nine first-mismatch rectangles: the exact complement becomes 49 boxes with mass 90,737,503,713,700. Exactly 25 completions are removed; the other 48 rectangles remain open.

Artifacts:
- `Raw10CryptidsLeaf.lean`: source-to-local nonhalting transfer, first-hole path, weighted leaf, box-0 containment, exact 49-box residual characterization, and conditional score-B consumer.
- `raw10-cryptids-leaf-crosswalk.cjs`: reproducible finite replay of the 68-certificate partition, source pin, holdout exclusion, first-use trace, and 25-completion subtraction.
- `reproduce-raw10-cryptids-leaf.sh`: CI reproduction using the accepted canonical77 base artifacts and pinned upstream source.

**Status:** the source theorem and finite routing evidence are identified, but the new Lean adapter has not yet passed its targeted CI compile. The conditional consumer still requires Covers for all 49 residual rectangles and every other canonical roster entry. This is not a raw10 parent closure or an exact BB(6) upper bound. Keep this intermediate work in `im-results/`.


## 2026-11-29: community 515/1094 holdout routing to Canonical37

The community holdout inputs are now pinned and grouped in the existing
crosswalk directory; the Canonical37 join is waiting on Agent40's
source-closed roster export. This is an extension of the historical
crosswalk, not a competing roster definition.

Reproduce the input index from the repository root with:

```sh
node im-results/agent19-hard-root-crosswalk/community-input-index.cjs
```

The script verifies the Git blob SHA of each source file before parsing,
checks the 515/1094 counts and positional group alignment, and writes
`community-input-index.json`.

### Pinned input facts

- `resources/11-29-2026-BB6_holdouts_515.txt`: 515 representatives,
  Git blob `bbfe3da3399afdba0256513554fa5734d6e99b24`.
- `resources/11-29-2026-BB6_holdouts_1094_eqv_515.txt`: 515 blank-line
  groups and 1,094 unique literal views, Git blob
  `d795200a073b49e3c649f0fc005f323d1a6f9bf7`.
- `resources/11-29-26-new-holdout-reductions.txt`: nine pending community
  proof rows, Git blob `aa99eaf6894cbf7bdcca181ccb6324c9e2865084`.

The 1094 groups align positionally with the 515 representatives: all 515
group first literals equal the corresponding representative. Stable
crosswalk IDs `H001`–`H515` are assigned by this source order. All 1,094
literal views are unique. Group-size distribution:

| Literals per group | Groups |
|---:|---:|
| 1 | 314 |
| 2 | 114 |
| 3 | 27 |
| 4 | 28 |
| 5 | 5 |
| 6 | 11 |
| 7 | 2 |
| 8 | 3 |
| 9 | 3 |
| 15 | 1 |
| 16 | 2 |
| 20 | 1 |
| 25 | 1 |
| 26 | 1 |
| 32 | 1 |
| 53 | 1 |

The nine pending overlay rows map to these equivalence groups. The community
IDs are preserved verbatim; repeated ID `#60` is disambiguated by the exact
literal and group ID.

| Community ID | Group | Literal views | Pending verdict |
|---:|---|---:|---|
| 120 | H024 | 1 | halt |
| 92 | H104 | 5 | nonhalt |
| 53 | H170 | 1 | nonhalt |
| 102 (draft) | H208 | 2 | halt |
| 64 | H247 | 1 | halt |
| 60 | H272 | 1 | halt |
| 60 | H336 | 1 | halt |
| 106 | H378 | 2 | halt |
| 66 | H485 | 7 | halt |

These are routing annotations, not locally verified certificates. If all
nine community proofs are accepted and integrated, the projected remainder
is 506 equivalence groups / 1,073 literal views; do not treat that projection
as a current solved count.

### Canonical37 join contract

The target is the current accepted successor roster
`BB6.Agent29Raw47AfterRaw112.roster37`, with source chain
Raw39 → Raw112 → Raw47. The crosswalk must consume the authenticated
source-closed export from Agent40, preserving each exact
`(address, partialTable)` pair and its source/artifact provenance. The
export is not yet present in this directory; Agent40 owns the exporter and
has been asked for its filename, schema, run ID, and artifact ID. Agent29
has been asked to confirm address-order details.

Once the export is available, the join will enumerate all 24 A/B-fixing
state permutations for every literal, apply the existing first-use
normalization, and require both:
1. compatibility with the exact Canonical37 partial table; and
2. agreement between the literal's first-use path and the roster entry's
   ordered address witness.

The final ledger will preserve the 515 group IDs, each literal index, all
matching roster indices/permutations, exact path witnesses, pending overlay
IDs, and pinned source blob/artifact hashes. No match will be interpreted
as a mathematical non-membership claim unless all 24 permutations and the
address-witness test have been exhausted.



### Current Canonical37 source-inventory diagnostic

The source-inventory report
`a10-raw112-after-raw39/canonical37-source-inventory.json` is contained in
artifact **15319967922** (`canonical38-raw39-raw112-accepted-delta`) from
workflow run [46280421329](https://github.com/FlareZ123/bb6/actions/runs/46280421329).
Its status is blocked, with 10,710 resolved modules, 35,337 import edges,
**27 missing modules, 44 ambiguous import occurrences, and zero cycles**.
The separate inspect-only run 46288114057 completed but uploaded no artifact. The 44 ambiguities are one repeated module
conflict, not 44 distinct libraries:

- `FastBiDFA` from Agent32 Raw42, SHA-256
  `81d2c237f055fa7c5073e337ddb3333f18fede9d9b67d9f46e1c765e1235c6db`;
- `FastBiDFA` from Agent32 Raw59, SHA-256
  `2fa5da4821b33a4ed50c850898f89dfb2fd1a7e981f392d97b4eb2a249640f6d`.

The accepted Raw39 source manifest inside the artifact pins
`FastBiDFA` to Agent32 Raw59. The export should use that explicit source
override.

The missing-source producers have been identified and handed to Agent40:

- The 18 `Raw57*Data` modules are generated by
  `im-results/agent1-raw57/merge_cuts.py`, which strictly merges four
  bounded proof-cut artifacts. From run **45912215362**, middle
  (**15161588755**), residual-a (**15164504491**), and residual-b
  (**15162872297**) artifacts exist; the early cut is missing because its
  matrix job was terminated by hosted-runner shutdown (exit 143) after
  generating all early roots and entering Lean closure compilation; there
  was no Lean diagnostic. Agent31's failed-job-only inspection confirms
  this is a runtime interruption, not a mathematical failure. Reuse the
  three successful cuts and retry only early. The 873 MB Raw57 parent
  artifact is separate and is not the source of these data modules.
- `FourHoleData` is generated by
  `im-results/agent31-three-hole-tnf/generate_four_hole.py`.
- `Raw112Data` is generated by
  `im-results/agent10-raw112-recovery/assemble_retry.py`.
- The five `Raw39*Complete` modules are produced by the Raw39 source
  consumer `im-results/agent11-raw39/consume_raw39_after_canonical40.py`.
- `Canonical41Extra63R61R67R59R122` is generated by
  `im-results/agent50-raw47-canonical41/consume.py`.

Agent40 and Agent42 have received the exact missing/ambiguous/cycle
diagnostic, source pins, and producer map; Agent1 has been asked about
recovery of the missing Raw57 early cut. Until the export is source-closed,
the 37-entry join is blocked. The input index above remains valid, but no
Canonical37 membership or non-membership claim is made.
