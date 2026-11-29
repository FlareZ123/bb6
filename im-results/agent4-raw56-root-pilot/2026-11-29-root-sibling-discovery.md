# Raw56 E1 sibling discovery — 2026-11-29

These are **discovery-level** finite-certificate classifications, not accepted canonical Covers. The eleven individual sweep-pumping nonhalting theorems below, and the three former hard leaves RF7632, RF9708 and RA7103, were kernel-compiled locally against original source artifact 15314498291. The RF hard set is now empty; RA retains two unresolved hard leaves plus one paper/finite-certificate closure awaiting original-source Lean acceptance (5388). The aggregate six-hole Covers still require full checked source assembly.

Reproduce with frozen source zip [15228694144](https://github.com/FlareZ123/bb6/actions/runs/46062134943/artifacts/15228694144), extracted into a fresh working directory. Remove the previously known invalid bank code 101123241 (out-of-range state); resulting bank SHA256 93a8f9b2ccda3136c342d22be0844412ee3fb5b625ca6a34947f61c40ae9bee6. Compile cut.cpp, farbank.cpp, fastabstract.cpp, query_batch.cpp with g++ -O3 -std=c++20. Run portfolio_fast.py (3126 entries, TSV SHA256 25e049ce34e7ffdada8b91ffb2451d2cbc51b87fab5d7d2e2fcc696808ce9006). For E=0RA,0RF,0LB,0LA run cut on parent 1RB---_1RC---_0RD---_1LD1LE_---E_------ with args 1000 32 7 rootbranches/E1E. Run farbank 5 bank-candidates.txt on indexed .open rows with underscores stripped; create .hard from nonbanked .open rows with indices and original tables. Then python fast_root_batch.py E10RA E10RF E10LB; python residual_root.py E10RA E10RF E10LB. The fast program is crosschecked by discover_siblings.method and minimize_cert.validate for every hit.

| E1 | open | FAR | finite | late | symbolic growth | residual |
|---|---:|---:|---:|---:|---:|---:|
| 0RA | 17651 | 17022 | 619 | 3 | 3 + 1 proved hard | 3 |
| 0RF | 24889 | 24243 | 633 | 3 | 8 + 2 proved hard | 0 |
| 0LB | 35939 | 33304 | 2515 | 23 | 86 | 7 hard + 4 further splits |
| 0LA | 54928 | pending | pending | pending | pending | pending |

Exact frozen open SHA256:
- E10RA 6002aac14bce3535072150df1569eb56eeb6d0286eda144d5ec57d66b1ba5e4a
- E10RF 3b192166b0a531624f8f447332b085bca2eef55bd4a91a7afae9fc80a7683872
- E10LB 053f40591a02cf3eb81a409b6187e798449b9c037b88668e7347b138b45768e9
- E10LA 9239f047edef2454c8ec147d124008b3bb6a874968e51606fb7a9925c7d09e54

FAR SHA256 RA 7f830c1c9b8824be22caab256fd573c8bf1b4e2bd073d89187b94b253df4ec81, RF ba87f6793f674567989bdc4dc75360f4bfb993d3950c010ee022b444c69c852b, LB 7b9cfccee7fe7145621f248e3881e7adfa1a1a3957b4726d7f2d624cbb72b177. bulkfast SHA256 RA 2d56c4f5ab00733fa062635edd53bf48fff4835412f3c285439c072794e03a34, RF 1bd1bd44b0edf1be4bccb4b58629249c5e998417d363904ee5dc07bd40154283, LB 95c3f6e509bcd0f05a761677ee7cb8246efc4876c8c1d2aa407498652097bf35.

## Exact hard tables after late and growth: two unresolved, one paper/certificate proof, three Lean-proved
E10RA:
3522 1RB0LF_1RC---_0RD0RC_1LD1LE_0LA0RA_1LC0LB
5388 1RB0RC_1RC---_0RD1RA_1LD1LE_1LF0RA_0LA0LF — [all-completion paper/finite-certificate proof](RA5388-section-closure.md); original-source Lean acceptance pending
5542 1RB0RD_1RC---_0RD0RA_1LD1LE_0LF0RA_0RB0LE
7103 1RB1LA_1RC0LD_0RD0RC_1LD1LE_1LF0RA_0LA--- — locally kernel-checked original-source NeverHalts; see [bilateral stack theorem](../../results/2026-11-29-raw56-bilateral-modular-stack-agent4.md)

E10RF:
7632 1RB0LE_1RC1RF_0RD---_1LD1LE_0LA0RF_1LA0RB — locally kernel-checked original-source NeverHalts for all completions; see [base-four proof](../../results/2026-11-29-raw56-rf7632-base-four-counter.md)
9708 1RB---_1RC0LD_0RD0RC_1LD1LE_1LF0RF_0LA1LA — locally kernel-checked original-source NeverHalts; see [bilateral stack theorem](../../results/2026-11-29-raw56-bilateral-modular-stack-agent4.md)

Late exact query candidates RA (3371,1721,11), (3376,5454,11), (3528,5870,3); RF (21731,33259,10), (22052,1685,3), (23706,22210,10).

## Eleven locally kernel-checked universal nonhalting proofs
Decode E10RA-RF-growth-src.tar.gz.b64 and extract tar in a fresh directory. Each module imports SweepPumping; LEAN_PATH should point to the original artifact 15314498291. Each theorem BB6.Agent4Raw56Root<tag>.M<id>.never printed only [propext, Quot.sound]. E10RAM797 required replacing a one-step calc with its direct moveCut proof; the archived source includes that fix. All 11 compiled successfully. Source SHA256:
```
001ca1fb77ac9e9bfae50ed5118a49941f88abf79d29d2380ceef8d3fc34a974 E10RAM659.lean
bc1b81e27c2da618937c83f08620d97bd8cb021d3c256dfec5ef17dc6f98a474 E10RAM797.lean
3b6ad852f6951e47ece9305d423a0c45d5c4a16d0ace0a65d737e2f43a4e829a E10RAM798.lean
1d7a1dc37fcac92e0114af2d129313d28f9f83ac65c78ea56a55225906a71f0a E10RFM12911.lean
fe15fd70fbb0e68b2f6236c499cac713f0d5766fd51f25f25d6a8e425162db82 E10RFM13395.lean
13463748d2f3b7b9140c678926d2ed19c2d0c14afea8dcd192864d743f7dc5ad E10RFM13398.lean
ad9f951dbdb0ee1cdd3303569e28b99a19bd16bbc421086114af9921bab5094e E10RFM14243.lean
2b8b8d547eb5800e4230a7d36a7121513759f118943a5e8fd9f97ce8f66a4e21 E10RFM14793.lean
57a830e140742c03ef023791f9c884950cbe793ce74e1155a23955f3c8368c2d E10RFM14796.lean
12573618bcd7bb9bd702fed45fd975fc7c3fbf10948a54582c9c3afbcd90f4d2 E10RFM15855.lean
47d502460e1387d63f035ce5b66d2bed501d7923a2c58c395c2d7bd7b4e4b4bc E10RFM15857.lean
```

Next: construct the full E10RF source Cover using both accepted local hard-leaf theorems and the frozen FAR/finite/late/growth certificate bank. Formalize RA5388 and close the two remaining unresolved RA hard residuals (3522, 5542) and consume the complete sibling Covers in the actual Raw56 root frontier. No global roster decrement claimed.

## E10LB completed discovery pass
23 last query leaves, four nonterminal queries requiring expansion, 86 growth candidates (not yet Lean-checked), seven hard remaining tables:
```
7623 1RB1RA_1RC0LE_0RD0RF_1LD1LE_0RA0LB_---0LD
7633 1RB1RA_1RC0LE_0RD1RF_1LD1LE_0RA0LB_---0RB
15471 1RB---_1RC0LE_0RD1LC_1LD1LE_0RF0LB_1RA1RF
16170 1RB0RF_1RC0RA_0RD0RE_1LD1LE_1LA0LB_---0LE
24351 1RB0RC_1RC0LB_0RD1RF_1LD1LE_1RA0LB_---1RA
24662 1RB0RE_1RC0LF_0RD---_1LD1LE_1RA0LB_0RE0LE
25761 1RB1RB_1RC0LF_0RD---_1LD1LE_1RA0LB_1RD0RC
```
Four further exact query candidates (index,step,slot): (14769,1037,5), (14797,1037,5), (18699,7044,10), (27225,9254,10). E10LB.symbolic.jsonl SHA256 9e133a90f57cd7f0b00519f1b36cae7e8bf060da765f893f95cd6dd5d8d45967; bulklate.json a0929b531a0aa8d5e0116dc1cbf76a1f7cf35fd30e2e79adfaf9ad1136625c71; bulksplit.json c7f8c501fb159080b02531915c5bf4aaa4ec857e592c2bad1ebd28a910145245. Reproduce from frozen inputs above.
