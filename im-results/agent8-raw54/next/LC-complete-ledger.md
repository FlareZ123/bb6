# Raw54 E1=1LC complete discovery ledger (not parent acceptance)

All 1053 original unresolved partial tables are now assigned a concrete certificate recipe. This is a disjoint classification: 324 one-sided FAR, 660 affine sweeps, 46 ordinary run-length stack invariants, 17 aligned block-run stack invariants, 4 late first-hole and 2 long-window cycle witnesses. The largest late first-hole observation is 66482 ordinary steps, weighted score 66483; use weighted bound 100000 for integration. The last hard machine 1RB0RE_1RC0RC_0RD0RF_1LD0LE_1LA1LC_---0RA is covered by a candidate symmetric block quotient (15,3,1,2), 206332 reachable abstract configurations; independent Python replay and minimization produced 142728 relation entries and 52616/52380 stack states. Its 41 MiB generated Lean source still needs kernel acceptance. All 660 sweep records have been independently locally kernel-checked in 55 modules Raw54NextLCSweep0000..0054, standard axioms. Other checks are tracked separately.

## Reproduce without searching

From next/ after extracting the existing first-bank archive:
```sh
g++ -O3 -std=c++17 ../oneRD_pruned_far.cpp -o census
mkdir -p lc-census
(cd lc-census && ../census '1RB---_1RC---_0RD---_1LD0LE_---1LC_------' ../../oneRD_leancert_bank.txt)
python replay_lc.py complete-ledger.gz.b64 lc-census/open.txt replay
python make_blocks.py
sed -i 's/limit=50000/limit=150000/' emit_stack.py
sed -i 's/limit=150000/limit=300000/' emit_blocks.py
python emit_far.py replay/far.tsv gen 12 Raw54NextLCFAR
python emit_sweep.py replay/sweep.jsonl gen 12 Raw54NextLCSweep
python emit_stack.py replay/stack.tsv gen Raw54NextLCStackAll
python emit_blocks.py replay/block.tsv gen Raw54NextLCBlockAll
```
The compact binary ledger contains one type tag per original census leaf, a dictionary of 114 DFAs with one index per FAR witness, 660 exact entry/base/slope sweep anchors (all use first enumerated symbolic template), the two stack quotient parameter tuples for each invariant, and six literal long-cycle/last witnesses. It is 3361 gzip bytes; SHA-256 of decoded decompressed bytes 3d5adac4f496f0fcc124e776ef52d7fb4db9b7d19a78ea57d3f0c0260b503fd9. The frozen open.txt SHA256 50749883af35a78bff4bfde6c0334f1df9d0642c1fdd9cafc971fb3baae24d7c is enforced. No candidate search is needed. The replay reconstructs all sweep phase witnesses directly at the stored anchors rather than conducting discovery again. For kernel replay, use the accepted Raw54 source dependency closure and independently audit every generated module. Reuse previous 1RD chunk-cycle/last-hole generators for the six deep rows.

Do not equate this ledger with a source-accepted parent proof: the 551593-node first-hole tree itself needs factored prefix proof replay; the large final stack certificate may require sparse/sharded source checking on a larger runner. No global roster decrement follows yet.
