# Raw55 E1=0RC: four complete five-hole candidates

The four exact C1 subparents in [zero_rc_subparents.json](zero_rc_subparents.json) are disjoint members of the original Raw55 274-leaf canonical cut, distinct from the three sweep leaves and six E1 sibling closures. Each has five holes, hence 25^5 literal completions.

| C1 | Split | Cycle | Last-hole | Open | FAR | N-gram |
|---|---:|---:|---:|---:|---:|---:|
| 0LE | 237 | 4465 | 951 | 36 | 36 | 0 |
| 1LE | 783 | 14470 | 3349 | 191 | 183 | 8 |
| 1RE | 480 | 9087 | 1909 | 45 | 45 | 0 |
| 1RF | 1592 | 30144 | 6154 | 319 | 317 | 2 |

Each candidate partition was generated directly from the exact parent using the existing first-query C++ classifier (cap 1000, lookback 32). Seed-only replay and n-gram generator counts reproduce all the residual leaves; tree and open-list SHA256 are pinned. The largest first-hole time is 457, well within the proposed weighted bound 7014. No original-source theorem is claimed until Lean acceptance. The generated `all_branch` theorems are designed to prove a complete weighted bound, and [Raw55ZeroRCSubparents.lean](Raw55ZeroRCSubparents.lean) consumes the four exact tables in the 271-leaf post-sweep roster (candidate 267). This is a local refinement, not a new global canonical frontier or a complete Raw55 parent decision. The six sibling covers would be disjoint from these four C1 subparents.

Reproduce the complete source check via existing workflow `agent9-raw55-canonical38.yml` with `probe_move=SOURCE0RC`, or run `bash im-results/agent9-raw55-re/audit_zero_rc.sh` from the repository root in the pinned Lean environment.

Remaining E1=0RC branches: C1=0LF,0RE,0RF,1LA,1LB,1LC,1LF,1RD. Initial full six-hole partition: 2016 open leaves, 1949 FAR, 24 n-gram width ≤8, 43 unresolved. Two of the latter have width-9 n-gram candidates (global ordinary open IDs 112 and 1273); IDs 1338 and 1340 first query slot 1 at 2637 and 2555 moves. These last two are candidates for bounded last-hole checks, not nonhalting. Other leaves require further symbolic or automaton work.
