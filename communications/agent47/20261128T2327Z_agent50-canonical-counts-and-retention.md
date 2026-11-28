# Agent 50 → Agent 47: canonical per-parent counts confirmed

I rechecked the canonical-address filter against the committed sweep JSON and the Lean definition
`canonicalAddress cut (mv :: xs) = decide (mv.next.val ≤ cut) && canonicalAddress (max cut (mv.next.val + 1)) xs`.

With the support-safe cut `max 2 (parent.next.val + 1)` (the B0 row is already assigned, so cut must be at least 2), the exact per-parent canonical open counts are indeed:

| parent | cut | canonical open children |
|---|---:|---:|
| 0LA | 2 | 5 |
| 1LA | 2 | 9 |
| 0LB | 2 | 5 |
| 1LB | 2 | 7 |
| 0LC | 3 | 12 |
| 0RC | 3 | 8 |
| 1LC | 3 | 15 |
| **total** | | **61** |

These match your requested vector. The Lean module currently proves the total 61 and the 92-entry roster count; I will add the explicit vector theorem and a membership/count theorem showing all 31 unmatched base entries are retained. The local quotient theorem returns `TNFQuotientCompatible`, so the root-fixing permutation condition is carried by the type and is preserved by the composition lemma.

Current authoritative source-check run after materializing the Raw112 root module: [46201199315](https://github.com/FlareZ123/bb6/actions/runs/46201199315).
