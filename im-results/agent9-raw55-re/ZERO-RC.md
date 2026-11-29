# Raw55 E1=0RC: ten complete five-hole candidate covers

Ten exact C1 subparents in [zero_rc_subparents.json](zero_rc_subparents.json) are disjoint members of the original Raw55 274-leaf canonical cut, distinct from three sweep leaves and other E1 sibling closures. Each has five holes, hence 25^5 literal completions. Total candidate mass: 97,656,250.

| C1 | Split | Cycle | Last-hole | Open | FAR | N-gram | Sweeps | Recursive |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0LE | 237 | 4465 | 951 | 36 | 36 | 0 | 0 | 0 |
| 1LE | 783 | 14470 | 3349 | 191 | 183 | 8 | 0 | 0 |
| 1RE | 480 | 9087 | 1909 | 45 | 45 | 0 | 0 | 0 |
| 1RF | 1592 | 30144 | 6154 | 319 | 317 | 2 | 0 | 0 |
| 0RE | 194 | 3738 | 655 | 70 | 69 | 0 | 0 | 1 |
| 0RF | 1065 | 20585 | 3675 | 236 | 235 | 0 | 1 | 0 |
| 1LA | 1090 | 20075 | 4819 | 177 | 174 | 2 | 0 | 1 |
| 1LC | 164 | 3202 | 548 | 23 | 22 | 0 | 0 | 1 |
| 1RD | 211 | 4076 | 772 | 6 | 5 | 0 | 1 | 0 |
| 1LB | 1060 | 20227 | 3862 | 292 | 274 | 2 | 2 | 14 |

Each complete candidate partition comes directly from the exact five-hole parent using the existing first-query C++ classifier (cap 1000, lookback 32). Seed-only FAR replay reproduces each cover, with exact open-list order, tree and open-list SHA256 pinned. N-gram witnesses are regenerated on source audit. Stage 1 contains four disjoint subparents, source run 46265523066. Stage 2 contains six additional disjoint subparents.

## Nested growth theorem

[Raw55ZeroRCRecursion.lean](Raw55ZeroRCRecursion.lean) gives one all-depth proof for nineteen exact partial machines. In the zipper convention (scanned cell is first of the left tape), put P=011, S=P^n suffix. For every arbitrary untouched left tail L, the E-to-B return satisfies:

    E(1L, P S) --3--> E(1000L, S)
                --T(n)--> B(1000L, S)
                --c--> E(1001L, S)
                --T(n)--> B(1001L, S)
                --d--> B(1L, P S).

Consequently T(n+1)=2*T(n)+3+c+d. The finite base cost is 4, 16 or 36, and the pair (c,d) is (8,5) or (10,7). The authentic B-empty family grows by one additional 011 block per positive-time epoch, from the exact machine-specific blank entry. All finite frame equalities and the induction were locally checked in Lean 4.36.0-rc2 with the exact copied Z0/run0/join0/rep definitions, using only propext and Quot.sound. Source-level NeverHalts transport and original dependency closure remain subject to CI. Seventeen of the nineteen tables are consumed in Stage 2; the other two are partial progress in the final two C1 cylinders.

## Status and replay

Stage 1: [Raw55ZeroRCSubparents.lean](Raw55ZeroRCSubparents.lean), candidate 271→267. Stage 2: [Raw55ZeroRCStage2.lean](Raw55ZeroRCStage2.lean), candidate 271→265 independently. If both accepted, the two sets are disjoint and their union leaves 261 post-sweep obligations before other sibling reductions. Neither is a new global canonical frontier or complete Raw55 decision.

Reproduce via `agent9-raw55-canonical38.yml` with `probe_move=SOURCE0RC` or `SOURCE0RC2`, or run `bash im-results/agent9-raw55-re/audit_zero_rc.sh 1` or `2` from the repository root with pinned Lean.

Only C1=0LF and C1=1LF remain in the E1=0RC canonical branch. Of the original 43 hard leaves, twelve remain after two width-9 n-grams, two late first queries, eight affine sweep candidates, and nineteen nested-return proofs (all discovery-level until source acceptance). The remaining IDs are 122,125,131,132,145,146,147,155,167,1195,1207,1246, indexed in the six-hole ordinary 0RC open list. The late one-hole candidates 1338 and 1340 first query slot 1 at 2637 and 2555 respectively.
