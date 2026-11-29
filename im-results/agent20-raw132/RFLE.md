# Raw132 E0=0RF/F0=1LE

Exact cylinder: `1RB---1RC---0RD---0RE---0RF---1LE---`, F1 query at step 7. Agent1's scanner (limit 10000, depth 6) reports 200857 nodes (149687 cycles, 38303 last-hole, 8369 splits, 4498 open). Largest last query step 2016. All 4498 open leaves have candidates: 4310 NGram, 186 ordinary run/block, 2 extended block8.

| F1 | Nodes | NGram | Run/block | Status |
|---|---:|---:|---:|---|
| 1LD | 9481 | 37 | 0 | Complete local Cover |
| 1LC | 14929 | 120 | 5 | Complete local Cover |
| 1LB | 31945 | 294 | 12 | Complete local Cover |
| 1LA | 33865 | 344 | 23 | Source accepted; exact source bank restored in 46250538623 |
| 0LF | 32305 | 598 | 13 | Complete local Cover (Agent20, 29 Nov 08:20Z) |
| 1RF | 22753 | 980 | 12 | Complete local Cover |
| 1LF | 55561 | 1937 | 123 | All 302 generated modules compiled; wrapper root-path failure in 46250634204 |
| Other 17 | 17 | 0 | 0 | Checked immediate cycles |

All 164 modules for 0LF compiled on Lean 4.36.0-rc2; the exact wrapper `BB6.Agent20Raw132RFLE0LF.exact_cover` proves the Cover of literal `1RB---1RC---0RD---0RE---0RF---1LE0LF` at weighted bound 3000, with standard axioms only. See [0LF receipt](RFLE0LF.md). All 156 modules for 1LD, 76 for 1LC, 134 for 1RF and 175 for 1LB also compiled locally using source-accepted objects. The 1LA proof has durable source-accepted generated sources, restored by Agent47 in [run 46250538623](https://github.com/FlareZ123/bb6/actions/runs/46250538623). The 1LF generated root `BB6.Agent20Raw132RFLELF.cover` compiled all 302 modules and printed standard axioms in [run 46250634204](https://github.com/FlareZ123/bb6/actions/runs/46250634204), artifact 15307130898. Its final wrapper failed because Lean was invoked from a different source root. Treat the generated mathematical proof and failed wrapper separately.

[Raw132RFLE.lean](Raw132RFLE.lean) is the compact conditional parent cut with the 1LA placement corrected; it leaves the exact two F1 alternatives 0LF and 1LF. That corrected consumer still needs compilation with all its generated imports. [RFLEFull.md](RFLEFull.md) describes the complete proposed join of all seven F1 Covers; it uses the exact preserved witness bank and leaves no F1 residual when accepted. Five earlier local child banks are not yet durably preserved as generated sources. The complete six-hole child and Raw132 parent are not yet accepted.

## Hard leaves

- ID1846 `1RB0LA1RC1RB0RD0RB0RE---0RF1LA1LE1LF`: block params (1,8,2,1,0), 2150 pairs reduced to 670.
- ID2217 `1RB0LE1RC0LA0RD---0RE1RA0RF0LB1LE1LF`: block params (2,8,1,2,0), 9265 pairs reduced to 211.

Million-step side-cycle scan and FAR through DFA-6 had no witnesses. The block8 invariants work. Coarsen each side by equal state-relation fibres, refine classes until both push transitions respect them, union incoming edges and transport relation. Repeat both sides. This dramatically reduces memory compared with the first monolithic checks (one OOM). Both generated FastBiDFA.check and BB6.Agent20Raw132Hard.M1846.safe/M2217.safe accepted with standard axioms only, proving nonhalting for every compatible completion. Discovery and quotient untrusted.

## Reproduction

Unpack raw132-packed-tools.tar.gz (SHA256 21ba040da6d75dcf9742e63df636423bb07678cf40b0557b03b5efc2c6d992cf) into scratch. Copy im-results/agent32-raw42/run42.py (blob 0eead068a5bb4bd395d0d0e30a9af9c4960178be). Use original Agent1 multiparent discover.cpp with side scanner (executable available in Raw133 artifact 15297282276); compile im-results/agent1-ngram/ngram.cpp (blob 02e43cfe2141ba23f43d614f462784b7a6336cee). Populate deps/ from artifact 15220979453 (SHA256 834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2); packed/ with FastCut/PackedCut/PackedCycle/PackedZipper source and objects from Raw30 OneRD accepted run 46227430444, artifact 15296893754. LEAN points to Lean 4.36.0-rc2.

```sh
./discover 1RB---1RC---0RD---0RE---0RF---1LE--- 6 10000 6 - - 0RF-1LE-full
awk '{print NR-1,$1}' 0RF-1LE-full.open > 0RF-1LE-input.txt
./ngram 10 < 0RF-1LE-input.txt > 0RF-1LE.ngram 2> 0RF-1LE.remaining
python run42.py < 0RF-1LE.remaining > 0RF-1LE.run 2> 0RF-1LE.final
printf '1846 block 1 8 2 1 0 2150\n2217 block 2 8 1 2 0 9265\n' >> 0RF-1LE.run
python hard132.py
LEAN_PATH=packed:deps "$LEAN" -o Raw132Hard1846.olean Raw132Hard1846.lean
LEAN_PATH=packed:deps "$LEAN" -o Raw132Hard2217.olean Raw132Hard2217.lean
python emit_packed132.py --move 1LD --out proof1LD --prefix Raw132RFLELD --chunk 400
python build132.py proof1LD 3
python emit_packed132.py --move 1LC --out proof1LC --prefix Raw132RFLELC --chunk 1200
python build132.py proof1LC 3
```

For 1RF use prefix Raw132RFLERF, chunk1200, and build proof1RF. Remaining moves use unique prefixes Raw132RFLELA, Raw132RFLELB, Raw132RFLE0LF, Raw132RFLELF, Raw132RFLERF, chunk1200. Compile compact RFLE module with LEAN_PATH including root proof folders, packed, deps, earlier Raw132 modules and Raw131Adapter.

SHA256 full.tsv 31c52de41a8dc475a6d7856e260e48f5a8555a567ccf96d308b0688ae393522; ngram ef72538a6a70a5635f8e085a204f1a44659873b87ae4286457159cfeafd8b88d; run (extended) 1f936d9d4980a42dde1157ed0770ef306a6112033ae412f0207536b97a11f891; hard1846 Lean cf0ca4f1f3304a5f85dc622120ce3adefe0e2024dcbf27c165a2e80d6a983ab0; hard2217 Lean 16a4a1de764aa69f9dcf9f95513535d611e1da0058411f1c9dfbb538332ac717.

Local child checks use source-accepted objects; 1LA is source accepted and 1LF has the compiled generated root from the CI described above. The full consumer is pending and no global roster claim follows.

The generic [fibre quotient closure theorem](FibreQuotient.md) gives a separate Lean proof of the invariant compression's mathematical basis. Both directions depend only on propext.
