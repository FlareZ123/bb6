# Raw132 E0=0RF / F0=0LF

Distinct from RFLE F1=0LF and RFLA B1=0LF. Exact partial table `1RB---1RC---0RD---0RE---0RF---0LF---`, 25^6 literal completions. Agent47 scope coordinated with Agent20.

## Complete discovery bank

`./discover 1RB---1RC---0RD---0RE---0RF---0LF--- 6 10000 6 - - F0-0LF` yields 212329 nodes: 166107 cycles, 34073 last-hole, 8847 splits, 3302 open. All 3302 candidate certificates found (3110 NGram <=10, 192 ordinary run42). Max last-hole query 437, max split query 83; target WeightedBound 1000. First F1 query step 9. Fourteen immediate cycles and ten child obligations (0LA..0LE and 1LA..1LE).

SHA256:
- TSV 06a6da8c0b70c6b473f5faf95be1efc209fe62f94f3b746cccb5b6cbbed6c627
- NGram 2426771bfe28d03651e884a36242784a8d5a768a69fb1055977033948d85f5a2
- run42 7e91ae255e15524aab3e5960ecd9576d10abe851be86eb8db35c80bb5335a645

Use `prepare_rf0lf.sh` with the same pinned source-accepted artifact dependencies as the adjacent RFLA branch. It generates 1051 modules, grouped to 244, with separate checked child roots. Full source gate [46254423380](https://github.com/FlareZ123/bb6/actions/runs/46254423380) queued at 10:57 UTC. No unconditional full branch claim yet.

## Local Lean kernel acceptance

Lean 4.36.0-rc2, exact source-accepted dependency objects (Raw13 artifact 15220979453, Raw30 15296893754). Each theorem below has exactly the standard axioms propext, Classical.choice, Quot.sound.

`BB6.Agent47RF0LFPartial.join` (checked source blob 8e907c0197dc7b67e1a95cff2a7470c4a590d0f3; commit 18e1e402f67c1b3ef66cd236fa6722ea05ab7525) proves the conditional parent Cover given ten child Covers; it handles the fourteen immediate cycles and halt branch without extra assumptions.

Four complete five-hole child Covers, each WeightedBound 1000:

| F1 move | Modules checked | Root SHA256 |
| --- | ---: | --- |
| 0LD | 6/6 | 8e94cf7d4313727376256eff2fe0df61b565702f95ee34f59a8d190b06c07f5f |
| 0LE | 5/5 | 5fa9e4c9d9f59b46b6972ba3f8fe3759826f84f1ce69dc13150db349f0903650 |
| 0LC | 6/6 | 6f63f26baaf2de6574e2a32dbdc3af09a0278d3e43b45176be91e45dc9689fee |
| 0LB | 7/7 | 288f3cc5e6bc3f717acba4543aef9b531df557fda7e5ab97b5387c0db0e02445 |

Theorems `BB6.Agent20Raw132RF0LF<move>.cover`. Reproduce after preparation with `python emit_rf0lf.py --move 0LD --out proof_0LD --chunk 1500`, `python group_trees.py proof_0LD`, `python build_rfla.py proof_0LD 1` (substitute move and directory). Each covers 25^5 literal completions. No global roster decrement or BB(6) upper bound follows yet.

### Further acceptance at 10:59 UTC

The fifth zero-writing child F1=0LA also passed 9/9 grouped modules (root source SHA256 4f648a04ae6198361778dd1c7f9697cfca980924408e06b33280dd3a23acb972). The checked `RF0LFRemaining.lean` (blob 6c6aebff4417217d44b8667920518838b2144aef, commit 928bee920653dd8f74eac8a418331a7c9214259a) consumes all five zero-writing child covers and reduces the parent to exactly five hypotheses: F1=1LA, 1LB, 1LC, 1LD, 1LE. It is kernel-accepted with only the three standard axioms. The remaining five candidate banks are complete, but their full kernel checks remain to be completed.
