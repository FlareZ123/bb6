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

Run `./full 1 500 8 full1` (full.cpp is discover.cpp from the repository). The 51,374 open tables have SHA256 601fcab410c114f0d18b6e060e9370aa8016a0ea6726d7526a8c72cedfd9bf91. Initial small asym NGram search (widths <=6) resolves 48,730 at discovery level. On 2,644 remaining tables, wider asymmetric NGram (<=12) and FAR <=5 together supply 2,029 candidates. Of 615 remaining, 12 side cycles and 13 first holes were discovered with 20,000-step simulation, leaving 590. Symmetric run/block DFA saturation supplied 579 candidate certificates (reuse agent32-raw42/run42.py), leaving eleven hard tables. All numbers in this paragraph are **untrusted discovery** and do not establish a child Cover.

The exact eleven tables are in hard-core.tar.xz:branch1.hard11. IDs refer only to the ordered 2,644-table subset, not global database IDs. Seven of the eleven now have locally checked original-source proofs:
- 2608 (A1 hole): **new binary-counter invariant**, arbitrary finite zero reserve, uniform carry and clear recurrences. The theorem BB6.Agent32Raw30Counter2608.never depends on propext, Quot.sound.
- 817 (F1 hole): exact periodic pump, entry 100, period 38n+145, checked through Agent46AutoPump. Standard propext, Quot.sound.
- 1535 (F0 hole): NGram widths 10,15 with 671 joint configurations; checked.
- 2606 (A1 hole): FAR six-state DFA 0010234010500, checked explicit masks.

- 248 (F1 hole): [Raw30Pump248.lean](Raw30Pump248.lean), entry 735, one periodic parameter, exact return cost 378n+920. Six arbitrary-tail sweeps and finite boundary traces prove all n. Theorem BB6.Agent32Raw30Pump248.never, only propext and Quot.sound.
- 220 (E1 hole): [Raw30Pump220.lean](Raw30Pump220.lean), entry 890, two coupled periodic blocks, exact return cost 78n+516. Replaces the earlier 22,312-state OOM NGram candidate with a small independent certificate. Theorem BB6.Agent32Raw30Pump220.never, only propext and Quot.sound.
- 2016 (D1 hole): [Raw30Nested2016.lean](Raw30Nested2016.lean), entry 934, state E at the left blank boundary. Nearest-first right tape R(a,b)=11(01)^a000(10)^b0. Exact all-parameter return (a,b)→(b,a+1) in (6a+14)b+6a+4b+27 transitions for a>0; inner returns transfer b alternating pairs into a left unary counter, then the terminal sweep swaps counters. The authentic pair (4,5) remains positive. Section theorem uses propext and Quot.sound; original-machine nonhalting uses standard propext, Classical.choice, Quot.sound.

Remaining hard IDs **846, 1167, 1965, 2005**. These seven local proofs are separate from the 2028-parent refinement. The candidate roster and other discovery-level certificates still need complete source-checking and parent assembly; there is no full 0LB Cover.

Reproduce hard proofs by extracting hard-core.tar.xz into a scratch directory alongside the earlier emit_direct.py and using the same dependencies (which already include SweepPumping and Agent46AutoPump). `python emit_hard.py .` produces the four generated sources (817,1535,2606 and candidate 220). Compile Raw30Counter2608.lean and Raw30Hard{817,1535,2606}.lean with LEAN_PATH=.:$DEPS and Lean 4.36.0-rc2. AsymNGram must be compiled as in Closure.md. The hard-core archive SHA256 is 0bc6d377d2c83924eacb56fecb257c11072d2af47b462adf16e7abaea9921c31. The direct proof source and exact witness parameters are included. For the three new proofs compile Raw30Pump248.lean, Raw30Pump220.lean and Raw30Nested2016.lean with LEAN_PATH pointing to the same artifact 15220979453 dependency closure (original sources and objects); all three were compiled locally with Lean 4.36.0-rc2. No global roster decrement or CI acceptance is claimed.
