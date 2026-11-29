# Six-hole child proof search

The exact Box27 quotient in [SYMMETRY_FRONTIER.md](SYMMETRY_FRONTIER.md) reduces the full source Cover to 128 representative obligations. The current objective is to discharge complete children, not simply report a union of partial predicates.

## New checked mechanism

[Box27OrbitTree.lean](Box27OrbitTree.lean) supplies a sound arbitrary-depth E/F symmetry-reduced partition auditor. A branch may use codes 0..20 instead of 0..24 only when a checked equality of the actual partial table with its E/F conjugate holds and the queried slot is fixed. The theorem uses the existing weighted score conjugacy and the exact finite code map. Its known-certificate leaves check literal table identity before importing a separate nonhalting proof. The original Lean 4.36.0-rc2 local dependency closure accepts split_ef_good and audit_sound with propext, Classical.choice, Quot.sound only (blob 76d20661bcc8f1a9ab05918c215fd0630f2e4e02).

[Box27D14V18Alternating.lean](Box27D14V18Alternating.lean) proves the all-time nonhalting of the partial table [8,17,11,2,13,13,14,18,23,-1,3,21], for every E1 value. At time 14 the relative tape is A, empty left, right 1010. For Q=1010, the family A, empty left, right Q^(k+1) reaches its successor in 22+8k moves. The proof composes arbitrary-tail four-step right and left sweep atoms, ten-step turn, and four-step finish; it uses the existing sweep and growth soundness lemmas. This resolves the only remaining row of the 14/18 computational classification after extended FAR and finite witness search. Original-source growth, never, and bound compile locally with standard axioms only (blob ad2aae04111e3345eac6b65c1aaa38a3c9c74924). It is not yet a complete source join for the child.

## Complete candidate partitions

The D0=12,D1=2 child has a 120,851-node complete partition: 4,834 halt leaves, 94,733 cycle leaves, 15,542 compressed last-hole leaves, and 908 two-sided finite-automaton leaves. The maximum observed live halt is 66; all 244,140,625 physical completions are assigned a witness. The generated 321-part proof is undergoing local kernel compilation. The 12/18 and 12/4 children have also been classified computationally, including longer finite traces / expanded FARs, but their full source theorems are not yet compiled. No extra reduction in the 128 canonical theorem is claimed at this checkpoint.

The deterministic initial materializer generate_sixhole_child.py reuses the existing five-hole discovery and certificate format, creates source chunks, and checks the exact total mass. It is intended for the complete 12/2 child first. It aborts on an unresolved leaf; Lean proves the bound only after the generated parts and complete source join compile. More advanced search and orbit generation are being developed; the source auditor never trusts the discovery algorithm.

## Completed original-source child: D0=12, D1=2 (18:28 UTC)

The entire 244,140,625-machine child is now **kernel-accepted** at weighted bound 255. All 321 certificate modules, the final 468-way-join module, and `Box27Child12V02Bound.source_bound` compiled under Lean 4.36.0-rc2 using the original source dependency closure; only propext, Classical.choice, Quot.sound. `Box27CanonicalAfter12V02.cover_iff_remaining` and `remainingCount` also compiled and reduce the exact parent obligation to **127 canonical keys** for all B≥255. The proven full-child physical coverage is now exactly 58% (70,800,781,250 / 122,070,312,500). No global raw10 decrement.

The generated certificate modules are materialized rather than checked in (about 439 MB of compiled module data). `generate_sixhole_child.py 12 7 2 BUILD_DIR` reproduces all 323 original Lean source files byte-for-byte; original aggregate SHA256 (filename + NUL + contents, sorted filenames) 3a45342434752b0ecf1f3f44a9975aa8de490923259f7125f2864fef69cedcb3. `compact_join.py BUILD_DIR/Box27Child12V02Source.lean` then generates the actual accepted final source, Git blob 8bd68f6caa1ffced91fc861a45a67a8dd9e1bd22. Copy the tracked Bound module to BUILD_DIR: final aggregate SHA256 4768cfec626a4f7e72548cd530f7b2eb782d03ece091a54256658dd66f372988 (324 source files). The `Box27Join` generic finite case lemmas have standard axioms only. They replace repeated omega tactics, cutting the final join from a memory-thrashing >2-minute attempt at the cgroup limit to a successful 4.13-second build (peak RSS 2.03 GB). Compile the Bound and CanonicalAfter12V02 modules after the generated source, as a normal original-source closure. `check_sixhole_child.py` automates the generated pieces given the compiled source dependencies and an absolute LEAN_PATH.

## 14/18 fully closed; 126 canonical children remain

D0=14, query D1=18: 95,526 audited nodes, 3,821 branches, 3,821 halt leaves (mass 13,853,525), 71,118 translated cycles (229,765,950), 15,052 last-hole leaves (376,300), 1,713 FAR leaves (144,825), and one alternating-growth certificate (25). Total 244,140,625; maximum observed live halt 156. The 176 proof chunks and compact final source join compiled locally under Lean 4.36.0-rc2. Both bound and source_bound depend only on propext, Classical.choice, Quot.sound. Its E/F conjugate D1=22 is also covered by the canonical transport.

Reproduce with `python3 generate_orbit_child.py 14 7 18 OUTPUT_DIR`, then apply `python3 compact_join.py OUTPUT_DIR/Box27Orbit14V18Source.lean` as documented for 12/2. The first 177 source files reproduce byte-for-byte; compact join gives the final accepted set of 178 files (aggregate filename+NUL+bytes SHA256 6acac5730cfa46c6d3727b37f6e78debce983b05a5cc9d1620433ebd8e533772). Before compacting the full source hash is e4813fc5bc33fb6042e68c08512fef11c363d282b330903a7d2c2478a962596a. Compile Core, then Part modules, then Source, followed by Box27CanonicalAfter14V18.lean. The latter was compiled successfully and checked both remainingCount=126 and cover_iff_remaining, with standard axioms only. The exact complete-child coverage is now 58.4%, or 71,289,062,500 physical tables. The smaller sweep-bank certificates are not added to this complete-child count.

## 2026-11-29 — proof-producing synchronized sweeps, counter returns, and complete 12/4 + 12/18 source closure

**Original-source acceptance:** [12/4 run 46227514879](https://github.com/FlareZ123/bb6/actions/runs/46227514879) and [12/18 run 46227517978](https://github.com/FlareZ123/bb6/actions/runs/46227517978) both succeeded at weighted bound 255. The former covers one physical child and the latter its two E/F-conjugate physical children. These add 732,421,875 tables to the previous exact full-child coverage, giving **72,021,484,375 / 122,070,312,500 = 59.0%** and 124 canonical obligations. This is Box27 only; global raw10 remains open.

| D0/D1 | Exhaustive discovery nodes | max live halt | weighted target | latest source state |
|---|---:|---:|---:|---|
| 12/4 | 92,160 | 110 | 255 | source CI success |
| 12/18 | 128,026 | 148 | 255 | source CI success |
| 12/20 | 271,901 | 195 | 255 | source CI success (later rerun) |
| 12/17 | 147,651 | 385 | 391 | source CI success (later rerun) |
| 12/3 | 190,569 | 417 | 423 | source CI success (later rerun) |
| 12/19 | 339,426 | 1681 | 1687 | source CI success 46255495511 |

The 12/20 proofs use four new exact partial-table growth recurrences: see Box27D12V20Alternating.lean and Box27D12V20Sweeps.lean. The 12/17 residuals use 18 synchronized one/two-block affine returns, three radix-4 counters, two nested sweep returns, a constant-cost local growth, and two six-phase returns. All recurrence bodies passed local exact zipper semantics preflight. Full original-source proof acceptance requires the pending child audit.

### Reusable synthesis

[sweep_synth.py](sweep_synth.py) searches synchronized variable-length blocks in both zipper stacks, discovers literal arbitrary-tail sweep atoms using symbolic prefix simulation, composes an exact affine return via the existing Lean sweep lemmas, and emits the recurrence proof. One or two growing blocks share the same symbolic index. All generated atoms use rfl and all-time nonhalting uses the existing growth soundness. No extrapolation from finite simulation is accepted. [dynamic_sweep_bank.py](dynamic_sweep_bank.py) integrates generated proof banks with the exact table-equality leaves of Box27OrbitTree. Reproduce 12/3 with generate_orbit_child.py 12 7 3 OUTPUT_DIR --synthesize, then compact_join.py OUTPUT_DIR/Box27Orbit12V03Source.lean.

[generate_12v19_counters.py](generate_12v19_counters.py) adds five six-cell binary-digit carry invariants and four three-cell radix-4 carry invariants. Each carries an arbitrary number of maximal digits, performs an arbitrary-tail return with zeroed prefix, and closes by induction on the digit grammar. Their nine full NeverHalts theorems and [Box27CanonicalD12Reduction.lean](Box27CanonicalD12Reduction.lean) were accepted by [original-source CI 46230188260](https://github.com/FlareZ123/bb6/actions/runs/46230188260), artifact 15297682139. The reduction proves 124 keys from four explicit child premises; 123 if 12/20 is accepted; 121 if 12/3 and 12/17 are also accepted. Those early failed runs were superseded by the accepted sibling artifacts 46255451581, 46255486154 and 46255490957, consumed and checked by the four-child join below. These are conditional exact equivalences, not unconditional parent closure. [lengthmod_far.py](lengthmod_far.py) discovers five additional certificates by tracking suffix bits jointly with stack length modulo n since the first nonblank bit.

### 12/19 final row proofs and complete child source-accepted

Of 149 initially unresolved leaves, 133 have locally checked synchronized-growth recurrence bodies, five have modular FAR witnesses, and nine have fully source-checked carry invariants. The two rows left are:

- **p0** `[8,20,11,22,13,13,12,19,4,17,6,-1]` (F1 hole). The 19-bit shift-register two-sided automaton in [`Box27D12V19FirstFAR.lean`](Box27D12V19FirstFAR.lean) is source-accepted in [run 46244140472](https://github.com/FlareZ123/bb6/actions/runs/46244140472). Its 119/213 stack states and 2,856 joint states close without an F1 query. [`generate_12v19_first_far.py`](generate_12v19_first_far.py) deterministically rebuilds the certificate; Lean checks the complete finite relation.
- **p1** `[8,24,11,4,13,13,12,19,6,9,14,-1]` (F1 hole). Agent 48's [`Box27NestedCounter.lean`](../agent48-box27-nested-counter/Box27NestedCounter.lean) supplies the arbitrary-tail digit/frame invariant and all-time return theorem; it was compiled and axiom-audited in the same source run.

[generate_12v19_conditional.py](generate_12v19_conditional.py) now places both source-accepted row proofs in the fixed bank through direct `fromNever` entries using the exact imported tables; no definitional-equality bridge is needed. The earlier failed full-child attempts were superseded by [46255495511](https://github.com/FlareZ123/bb6/actions/runs/46255495511), whose complete original-source closure passes at weighted bound 1687 (artifact 15310626028). [Box27D12AcceptedJoin.lean](Box27D12AcceptedJoin.lean) consumes this and the three accepted sibling artifacts 46255451581, 46255486154, 46255490957. Its [source audit 46278234571](https://github.com/FlareZ123/bb6/actions/runs/46278234571) passed: the exact 120-key parent equivalence retains the earlier 12/2, 12/4, 12/18 and 14/18 bounds as explicit premises. The D0=12-only bound 1687 needs just the first three premises. Together with those independently accepted bounds this removes the entire D0=12 representative group. No global Cover decrement is claimed.

## D0=14 frontier: exact new partitions and counter grammars

| Child | Discovery nodes | Max live halt after rescue | Weighted target | Status |
|---|---:|---:|---:|---|
| 14/3 | 113381 | 873 | 879 | complete candidate: 21 synchronized sweeps, one additional factor FAR, seven exact counter grammars; source CI 46280993584 |
| 14/4 | 125306 | 205 | 255 | complete candidate: 2587 FAR, seven late last-hole witnesses, one late cycle among 2595 timeouts; source CI 46278629487 |
| 14/19 | 216451 | 449 | 455 | 17 unresolved rows after extended search |
| 14/20 | 295626 | 256 | 262 | six unresolved rows after extended search |

Each child represents exactly 244140625 physical completions. The 14/3 partition starts with 3358 timeout leaves; standard FAR/rescue closes 3329, synchronized sweeps close 21, the new global-factor FAR closes one, and the seven counter grammars close the rest. The last seven rows are recorded in COUNTER14_ROWS in [generate_orbit_child.py](generate_orbit_child.py); they are incorporated in the exact checked bank by [dynamic_sweep_bank.py](dynamic_sweep_bank.py).

- [Box27D14V03Counter.lean](Box27D14V03Counter.lean): five variants of a three-bit digit counter. The grammar permits a variable digit at each even index and forces the following digit to zero. Arbitrary-tail carry macros transform a pair of digits while growing a unary left stack, unwind it, and establish a strictly positive return to the grammar.
- [Box27D14V03CapCounter.lean](Box27D14V03CapCounter.lean): sixth variant, with a dependent grammar distinguishing two sentinel phases (101 versus 1001) and an odd-length restriction in the second phase.
- [Box27D14V03QuadCounter.lean](Box27D14V03QuadCounter.lean): seventh variant, with two-bit digits separated by zero and a variable terminal marker. Saturated carry and return preserve the grammar.
- [refined_far.py](refined_far.py): reusable global factor-set and depth-residue abstraction refinements. Eleven targeted successful descriptors (one for 14/3, nine for 14/19 and one for 14/20) are saved; the generated finite relation is independently checked in Lean.

The three counter modules' inductive cores passed local Lean 4.36.0-rc2 preflight with the copied exact zipper definitions (not an original-source dependency closure). All seven rows have one unconstrained transition F1; their all-time nonhalting proofs cover every completion. Original-source acceptance of these theorems and the complete 14/3 and 14/4 joins remains pending. Reproduce using generate_orbit_child.py 14 7 3 OUTPUT_DIR --synthesize or generate_orbit_child.py 14 7 4 OUTPUT_DIR, then compact_join.py as above. The manual source audit workflow has distinct modes child14v03 and child14v04.
