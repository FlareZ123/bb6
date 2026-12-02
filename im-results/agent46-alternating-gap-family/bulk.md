# Exact homogeneous sweep acceleration

The six-machine counted recurrence in gap-run.md admits a second compression by run-length encoding both lists. Two bulk laws suffice:

1. At m=0 and R=2:1^(2k):W, with k>=1, k ordinary A0 transitions push 3^k onto G, leave R=2:W, cost 6k, displacement +4k. Each consumes two singleton runs and increments the next singleton back to 2. Here the displayed 2:1^(2k) includes the first 2, followed by 2k ones.
2. At m=1, G=3^k:G', R=2:W, k>=1, k A1 transitions give G', R=2:1^(2k):W, cost 4k, displacement -4k.

Both follow by induction on k from the exact list laws. The B branch already removes an entire maximal run of gap1. No probabilistic shortcut or extrapolation is used. Consecutive equal symbols are stored as (symbol,count) with checked integer counts. Primitive totals are accumulated in BigInt.

`node bulk.js 1000000` reproduces these exact finite blank-prefix runs (cost excludes any future halt; gate means A1, first gap1; the second gap at every observed gate was 3).

| F0 | Successful primitive moves | Uncompressed A macros | Gates | Maximum combined RLE blocks |
|---|---:|---:|---:|---:|
| 0RB | 29268815496 | 5853475349 | 6 | 32 |
| 0RE | 28193172100 | 5638331197 | 7 | 32 |
| 1LB | 28193172114 | 5638331197 | 7 | 32 |
| 1LA | 28649208834 | 5729539306 | 2 | 31 |
| 1RA | 24698923612 | 4939490629 | 3 | 33 |
| 0RA | 24908150412 | 4981324001 | 11 | 34 |

The first 10,000 bulk iterations for each variant were checked against the nonbulk counted recurrence, including exact endpoint, step count and head displacement. The base recurrence had already been compared to the literal primitive interpreter. These are finite exclusions only. The 0RE/1LB counts differ by 14, exactly two per observed F0 gate, as predicted by the conditional local merge identity; no unconditional merge theorem is claimed.

The sparse run-list shapes suggest a next step: certify affine repeated traces on RLE counts, including every positivity/branch/parity guard, rather than merely extending this finite horizon.
