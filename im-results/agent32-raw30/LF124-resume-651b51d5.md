# LF124 proof recovery (source 651b51d5)

The nine macro rules and closed invariant have already been discovered. Do not rerun discovery or compile successful groups again if the latest source gate fails on a slow group.

Latest gate: https://github.com/FlareZ123/bb6/actions/runs/47127863916

At 14:37Z, four groups had accepted exact kernel artifacts:

| group | artifact ID | SHA256 |
|---|---:|---|
| 0 | 15733646852 | 4ab5e8470b8a756fafefe9dce559bb8b04b7aae669c053d9194730418ded98a8 |
| 3 | 15733212126 | 93ebad5262e1f3f33106768aaabdc7516d667bbd25e91ac601e0c20a4d1dee21 |
| 4 | 15734390858 | e8e1ecdbcbf9a8c8295fa1199942300b4fb8e04730bc164550c8c224375f26ac |
| 5 | 15733031955 | 90fb2d4d4d0a2b211fa2e79cb7e0082ff269cd5ef16952596201359248f530b6 |

Groups 1 and 2 were still running. If they fail, identify the costly declarations by compiling individual submodules in those two groups (with exact source and same imported Core). Use the four accepted artifacts above as-is. Reassemble the two original group module names by importing their submodules, then run the original join module. This preserves the other group's imported theorem names. The arbitrary suffix high rule uses open-term rfl; shorter finite step blocks or explicit prefix reduction are possible if a single declaration is the bottleneck. No need to search for new tape invariants.

Full LF34 accepted artifact: 15733312044 f7049f8b1e5e5719d4340dd3d6192ef599130656ce5f8cfc890903da2835d189. Full LF91 and 82 block pins already embedded in fetch_lf_inputs.sh. Only after LF124 final join succeeds create lf-growth-accepted.tsv with these two complete growth receipts, format `id digest cover`, and launch full ZeroREOneLF (bound 400000). The missing manifest is a deliberate gate, not a bug. Do not claim a child Cover until final assembly acceptance.
