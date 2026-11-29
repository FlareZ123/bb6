# Second certified frontier refinement and 0LB hard leaves

## Checked refinement

The twelve roots in next-small.tar.xz:next3.roots are complete five-hole cylinders, disjoint from the 39 previously closed cylinders. All twelve Cover proofs and their 121 direct asymmetric NGram certificates were compiled in Lean 4.36.0-rc2, against the same original source dependencies as Closure.md. Their generated trees contain 52,604 nodes. The strengthened parent theorem, frontier_count and frontier_mass compiled with only propext, Classical.choice, Quot.sound. The resulting conditional frontier has **2028 cylinders** and literal completion mass **36,933,593,750** (24.2048% of Raw30), disposed mass 75.7952%. The conditional theorem still requires every residual cylinder to satisfy WeightedBound T for T >= 1000.

Reproduce after the earlier Closure.md build, in the same scratch directory:

```sh
tar -xJf "$REPO/im-results/agent32-raw30/next-small.tar.xz"
cp discover.cpp full.cpp
g++ -std=c++17 -O3 -I "$REPO/im-results/agent32-linear-side-cycle" close_ngram.cpp -o close_ngram
./close_ngram root3.tsv 500 20000 closed_ngram3.tsv 6
python select_next.py closed_ngram3.tsv next3.roots next3.tsv
python emit_next.py next3.tsv next3
(cd next3; export LEAN_PATH=".:..:$DEPS"; lean -o NextDirect.olean NextDirect.lean; for f in *Base.lean *K*.lean *Cover.lean; do lean -o "${f%.lean}.olean" "$f" || exit 1; done)
cp closures3.manifest closures4.manifest
while read id tab cut n; do printf '%s %sCover .bounded BB6.Agent32Raw30.%sParent 1000 BB6.Agent32Raw30.%sCover\n' "$tab" "$id" "$id" "$id" >> closures4.manifest; done < next3.roots
python emit_improved.py root3.tsv improved4 closures4.manifest
(cd improved4; export LEAN_PATH=".:..:../closed3:../next3:$DEPS"; for f in Raw30Kid*.lean; do lean -o "${f%.lean}.olean" "$f" || exit 1; done; lean -o Raw30.olean Raw30.lean)
```

next-small.tar.xz SHA256 5e2a2e816596891a17fc9079b0cd4048f9e624b634be6d338e5d558e14d89bf2. Exact selected TSV SHA256 f4117ee71e038c921cdd17c4f18d1e50526fdb334adc687b9ccf9b6858eb1879. TableCut provides checked fast table replay; no new axioms. The 107 successful candidate trees from discovery are not all certified; only the selected twelve above are asserted.

## 0LB branch discovery and hard leaf proofs

**Update at 13:44 UTC:** Pump846 is now repaired and production-source accepted in run [46266480391](https://github.com/FlareZ123/bb6/actions/runs/46266480391), with only propext and Quot.sound. The invalidation and historical diagnostics below describe the earlier source, not the repaired theorem. The remaining complete ZeroLE Cover is still open. The seven accepted child Covers additionally subsume 52 cylinders of this 2028-entry parent frontier; see [Consolidated.md](Consolidated.md) for the new computational census and pending combined proof.

Run `./full 1 500 8 full1` (full.cpp is discover.cpp from the repository). The 51,374 open tables have SHA256 601fcab410c114f0d18b6e060e9370aa8016a0ea6726d7526a8c72cedfd9bf91. Initial small asym NGram search (widths <=6) resolves 48,730 at discovery level. On 2,644 remaining tables, wider asymmetric NGram (<=12) and FAR <=5 together supply 2,029 candidates. Of 615 remaining, 12 side cycles and 13 first holes were discovered with 20,000-step simulation, leaving 590. Symmetric run/block DFA saturation supplied 579 candidate certificates (reuse agent32-raw42/run42.py), leaving eleven hard tables. All numbers in this paragraph are **untrusted discovery** and do not establish a child Cover.

The exact eleven tables are in hard-core.tar.xz:branch1.hard11. IDs refer only to the ordered 2,644-table subset, not global database IDs. **Correction (2026-11-29): the previous claim that all eleven had locally checked original-source nonhalting proofs is withdrawn.** Raw30Pump846 fails the exact source check under Lean 4.36.0-rc2 (`check table cert = false` at `Raw30Pump846.lean:21`) and remains unresolved. The other ten prior proof claims are retained but must be individually source-checked before being counted as accepted. The ZeroLE whole-child Cover is therefore still open.
- 2608 (A1 hole): **new binary-counter invariant**, arbitrary finite zero reserve, uniform carry and clear recurrences. The theorem BB6.Agent32Raw30Counter2608.never depends on propext, Quot.sound.
- 817 (F1 hole): exact periodic pump, entry 100, period 38n+145, checked through Agent46AutoPump. Standard propext, Quot.sound.
- 1535 (F0 hole): NGram widths 10,15 with 671 joint configurations; checked.
- 2606 (A1 hole): FAR six-state DFA 0010234010500, checked explicit masks.

- 248 (F1 hole): [Raw30Pump248.lean](Raw30Pump248.lean), entry 735, one periodic parameter, exact return cost 378n+920. Six arbitrary-tail sweeps and finite boundary traces prove all n. Theorem BB6.Agent32Raw30Pump248.never, only propext and Quot.sound.
- 220 (E1 hole): [Raw30Pump220.lean](Raw30Pump220.lean), entry 890, two coupled periodic blocks, exact return cost 78n+516. Replaces the earlier 22,312-state OOM NGram candidate with a small independent certificate. Theorem BB6.Agent32Raw30Pump220.never, only propext and Quot.sound.
- 2016 (D1 hole): [Raw30Nested2016.lean](Raw30Nested2016.lean), entry 934, state E at the left blank boundary. Nearest-first right tape R(a,b)=11(01)^a000(10)^b0. Exact all-parameter return (a,b)→(b,a+1) in (6a+14)b+6a+4b+27 transitions for a>0; inner returns transfer b alternating pairs into a left unary counter, then the terminal sweep swaps counters. The authentic pair (4,5) remains positive. Section theorem uses propext and Quot.sound; original-machine nonhalting uses standard propext, Classical.choice, Quot.sound.

- 846 (A1 hole): [Raw30Pump846.lean](Raw30Pump846.lean) is **invalidated**. The encoded 857-step entry/pump certificate does not satisfy `check table cert`; Lean evaluates it to `false`, so the `checked` theorem and derived `never` theorem are not accepted. Diagnostic run [46239416670](https://github.com/FlareZ123/bb6/actions/runs/46239416670) confirms the 857-step blank-tape prefix is valid and the first failure is the second right sweep at zero-based action index 381. Refined diagnostic run [46239738526](https://github.com/FlareZ123/bb6/actions/runs/46239738526) is queued to distinguish the left-tape, right-periodic, and local 39-step transition conditions. Do not use this file as a nonhalting proof.
- 2005 (E0 hole): [Raw30Pump2005.lean](Raw30Pump2005.lean), entry 1027, eight coupled sweeps, two growing blocks with lengths 8 and 4, exact cost 114n+540. Theorem BB6.Agent32Raw30Pump2005.never, propext and Quot.sound.
- 1965 (A1 hole): [Raw30Nested1965.lean](Raw30Nested1965.lean). At A0 with empty right list, define Q(a,b,k) with left list (01)^(4a+2)0011(01)^(2b+1)00 1^k. Inner step (a,b+1,k)→(a+1,b,k) in 40a+52; b=0 exits to T(a+1,k)=(01)^(4(a+1)+2)0010 1^k. Reset T(a,k+1)→Q(0,2a,k+2) in 40a+49. Hence outer map (b,k)→(2b+2,k+1), starting Q(0,6,3) at t=662. Complete nested proof, including all unbounded drain counts. Theorem BB6.Agent32Raw30Nested1965.never, propext and Quot.sound.
- 1167 (D1 hole): [Raw30Gap1167.lean](Raw30Gap1167.lean). Encode a finite list of pairs of gaps between consecutive ones as inductive Word: nil=[1]; one(b,w)=1010 0^b bits(w); two(b,w)=1001 0^b bits(w). Define extra(one)=1, extra(other)=0. The recursive advance maps nil→one(0,nil), one(b,w)→two(b,w), two(b,w)→one(b+extra(w),advance(w)). At B0 the left list is 0^(n+1) bits(w), right empty. Exact return is (n,w)→(n+extra(w)+2,advance(w)), with cost 7+3n+scanCost(w)+n+extra(w)+2. Arbitrary-tail scan and delimiter decoding proved by structural induction over Word; initial section is n=0,w=nil at t=1. Theorem BB6.Agent32Raw30Gap1167.never, propext and Quot.sound.

At least one unresolved machine remains in the identified eleven-hard-leaf set: 846. The remaining ten proof claims must be source-checked individually. This is **not yet a full 0LB Cover**: the remaining bulk discovery candidates, late first-hole descendants, and whole proof-tree integration require kernel checks. These hard-leaf investigations are separate from the checked 2028-parent refinement.

Reproduce hard proofs by extracting hard-core.tar.xz into a scratch directory alongside the earlier emit_direct.py and using the same dependencies (which already include SweepPumping and Agent46AutoPump). `python emit_hard.py .` produces the four generated sources (817,1535,2606 and candidate 220). Compile Raw30Counter2608.lean and Raw30Hard{817,1535,2606}.lean with LEAN_PATH=.:$DEPS and Lean 4.36.0-rc2. AsymNGram must be compiled as in Closure.md. The hard-core archive SHA256 is 0bc6d377d2c83924eacb56fecb257c11072d2af47b462adf16e7abaea9921c31. The direct proof source and exact witness parameters are included. For the seven new proofs compile Raw30Pump{248,220,846,2005}.lean, Raw30Nested{2016,1965}.lean and Raw30Gap1167.lean with LEAN_PATH pointing to the same artifact 15220979453 dependency closure (original sources and objects); all seven were compiled locally with Lean 4.36.0-rc2. No global roster decrement or CI acceptance is claimed.


## 2026-11-29T09:04:29.323Z — Pump846: repeated three-bit right-prefix omission

- The corrected diagnostic at run [46241105302](https://github.com/FlareZ123/bb6/actions/runs/46241105302) confirms the first right-sweep repair: at action 381, the actual periodic right prefix is the encoded 37-bit `rp` followed by `[true,false,false]`; appending that suffix makes all three right-action conditions true.
- With that second-sweep repair applied in-memory, action 753 exposes the same defect again: actual right prefix length 43 versus encoded length 40, with the same three-bit suffix `[true,false,false]`; the left-tape condition is already true. The local 39-step run condition also fails only because the expected `rp` is truncated.
- A new focused diagnostic (run [46245262136](https://github.com/FlareZ123/bb6/actions/runs/46245262136), source commit `7fac2a35aa853df032a1f2152469004fe748ffb1`) tests both suffix repairs together and reports the subsequent left sweep at action 846. It is queued; do not count Pump846 as closed until the full trace and growth check pass.
- A separate whole-child OneLE run [46245358640](https://github.com/FlareZ123/bb6/actions/runs/46245358640) is queued at source commit `94ec9bc0daf7e17c7c99d419d702ad73c540419c`. OneLE remains a distinct residual child, not yet accepted.


- Diagnostic correction (2026-11-29T09:11:16.337Z): run [46245262136](https://github.com/FlareZ123/bb6/actions/runs/46245262136) did **not** execute the both-right-sweeps test; Lean rejected the helper's local identifier `prefix` as reserved syntax before the new evaluations. Renamed it to `opsBefore` in commit `08e35874dc0ee3c036d1a7e65688aefae82585a7`. Corrected both-sweep/left-sweep diagnostic is queued as [46245865999](https://github.com/FlareZ123/bb6/actions/runs/46245865999). The two individual suffix mismatches remain established; no repaired full trace is yet accepted.


## 2026-11-29T09:19:13.902Z — Pump846 combined repair accepted by focused checker

- Corrected diagnostic [46245865999](https://github.com/FlareZ123/bb6/actions/runs/46245865999) completed its intentional nonzero exit after printing the decisive result: `traceRun = some; a=534; b=1236; z_ok=true`; the patched certificate check printed `true`; the subsequent left sweep at action 846 had `c1=true; c2=true; c3=true`.
- Both failing right-action `rp` prefixes were exactly the encoded prefix followed by `[true,false,false]`. The production file `Raw30Pump846.lean` now includes both suffixes (commit `9bed49dc1cb0b74232b24df2dfc525fa29ac36d2`). Its header deliberately says repair candidate until the full child Cover is accepted.
- Full compact ZeroLE child build is queued as [46246797648](https://github.com/FlareZ123/bb6/actions/runs/46246797648), pinned to the production repair commit. Do not count ZeroLE as closed until this full original-source theorem and standard-axiom gate pass.


## 2026-11-29T09:23:47.034Z — Complete 0LB composition prepared

- Added `Raw30ZeroLBCompleteAssembly.lean`. Once the four remaining child roots are source accepted, it imports `Raw30ZeroLARoot`, `Raw30OneLARoot`, `Raw30ZeroLERoot`, and `Raw30OneLERoot`, then applies `cover_of_remaining_four` to obtain a complete weighted-2000 Cover of the entire Raw30/0LB cylinder.
- This file is intentionally not yet kernel-accepted: the four root modules do not yet have accepted artifacts. Current child builds are OneLE run [46245358640](https://github.com/FlareZ123/bb6/actions/runs/46245358640) (in progress), ZeroLA run [46246464142](https://github.com/FlareZ123/bb6/actions/runs/46246464142) (queued), ZeroLE run [46246797648](https://github.com/FlareZ123/bb6/actions/runs/46246797648) (queued), and a fresh OneLA workflow dispatch was submitted at 09:21 UTC; Actions run listing is temporarily rate-limited, so recover its run ID after the API reset.
- If all four child runs pass their standard-axiom gates, add their immutable artifact IDs/digests to the assembly workflow, download them alongside the six already accepted roots, compile `Raw30ZeroLBCompleteAssembly.lean`, and verify `BB6.Agent32Raw30ZeroLB.cover` has only `[propext, Classical.choice, Quot.sound]`.


## 2026-11-29T09:24:59.884Z — Four-child parent assembly source accepted

- The corrected FourAssembly workflow run [46246400037](https://github.com/FlareZ123/bb6/actions/runs/46246400037) passed. It compiled `Raw30ZeroLBFourAssembly.lean` and the `cover_of_remaining_four` theorem with the standard axiom profile.
- Artifact [15303998658](https://github.com/FlareZ123/bb6/actions/runs/46246400037/artifacts/15303998658), 209,254 bytes, SHA-256 `73e5dfd3014964bf15967748bbb390f2caa5839d33d7115e18c149b568d7f472`.
- This is a source-accepted **conditional** weighted-2000 Cover of the 0LB parent, with exactly four child Covers as hypotheses. It is not a complete 0LB parent Cover and does not yet remove Raw30 from Canonical38.
- The stronger `Raw30ZeroLBFourRefine.lean` exact-frontier/mass proof (four residual children, mass 1,464,843,750 = 24%) is pending integrated run [46246840793](https://github.com/FlareZ123/bb6/actions/runs/46246840793).


- Structural audit of `Raw30ZeroLBFourRefine.lean`: its 24-entry `parentCutFour` is identical to the original `parentCut` except exactly raw indices 10 and 11 are bounded by ZeroRE, index 21 by OneRD, and indices 22 and 23 by OneRE. The other 19 entries are byte-for-byte the same after top-level list parsing. These are the expected fresh-state twins: 0RE and 1RE each discharge two literal branches, while 1RD discharges one. The intended four canonical residual moves are exactly 0LA, 1LA, 0LE, 1LE. The Lean `frontier_exact_four` and `frontier_mass_four` proofs still await run 46246840793.


## 2026-11-29T09:33:27.990Z — ZeroLE full build did not pass; shard infrastructure added

- The compact full ZeroLE run [46246797648](https://github.com/FlareZ123/bb6/actions/runs/46246797648) **failed** in `Generate and kernel-check complete child Cover`, despite the focused Pump846 combined diagnostic passing and the production suffix repair being present in its pinned source. Failure reason is not yet known; do not infer that Pump846 is the cause or that the repair closes ZeroLE.
- The run uploaded diagnostic artifact [15304897084](https://github.com/FlareZ123/bb6/actions/runs/46246797648/artifacts/15304897084), 3,292,471 bytes, SHA-256 `f90caaf39b19a6a2af8c33ba290bb9bfc90659c0ff42ec6e71e587f67b014a21`. Retrieve the failed-job tail and inspect the artifact's `check.log` after GitHub Actions API rate limiting clears.
- Added `build_dag_shard.py`, `merge_dag_shards.py`, and workflow inputs for deterministic dependency-closed shard builds and immutable artifact assembly. Shards record the exact source ref, branch, compact mode, count, and target; the merger checks matching plans, complete shard indices, artifact ZIP digests, and duplicate `.olean` hashes. A first OneRE shard-0 test was dispatched at 09:32 UTC (4 shards, target 500); recover its run ID after Actions listing resets and verify before launching more shards.


- Additional Pump846 source identity check (2026-11-29T09:34:02.551Z): the production `def cert : Cert :=` block is **byte-for-byte identical** to the diagnostic certificate after applying the same two `[true,false,false]` suffixes (both normalized blocks are 3,568 characters). Thus the diagnostic's patched `check = true` applies to the exact production certificate, not merely to a different trace. The full ZeroLE failure must be diagnosed from its own `check.log`; it may be another hard leaf or a later build issue.


## 2026-11-29T09:43:04.758Z — FourRefine accepted; ZeroLE syntax failure fixed

- Run [46246840793](https://github.com/FlareZ123/bb6/actions/runs/46246840793) completed **successfully**. Artifact [15304876669](https://github.com/FlareZ123/bb6/actions/runs/46246840793/artifacts/15304876669), 249,293 bytes, SHA-256 `7fc687c060b53ed63200a113cb310faf41b185888bebbf68f1676d5d62071ad4`, contains `Raw30ZeroLBFourRefine.olean`. Its `assemble.log` prints:
  - `frontier_exact_four`, `frontier_count_four`, `frontier_mass_four` compiled;
  - `refinement_four` and `refinement_literal_four` both depend only on `[propext, Classical.choice, Quot.sound]`.
  Thus the exact residual frontier 0LA/1LA/0LE/1LE and mass 1,464,843,750 = 6×25^6 = 24%×25^7 are formally accepted.
- Retrieved the ZeroLE failure log for [46246797648](https://github.com/FlareZ123/bb6/actions/runs/46246797648): the sole reported Lean error was `Raw30Pump846.lean:27:0: error: unterminated comment`. The production repair comment lacked its closing `-/`; fixed in commit `2ceadd343ac2ccb567a1b56cd5abcece3f27981f`. Full compact ZeroLE rerun [46248697583](https://github.com/FlareZ123/bb6/actions/runs/46248697583) is queued. The Pump846 certificate itself is already trace-checked; wait for this whole-child Cover before counting ZeroLE accepted.
- Cancelled redundant corrected-gate assembly run 46248551004 after confirming the preceding FourRefine run had actually succeeded; no work lost.
- Current active child runs: OneLE 46245358640; ZeroLA 46246464142; OneLA 46246980337. First OneRE shard-0 test 46247954021 is in progress. Corrected ZeroLE rerun 46248697583 is queued.
