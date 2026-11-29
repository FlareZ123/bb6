# Raw34 D1=1RD, C1=0RA (code 8): six-hole Cover assembly

Parent [21,0,22,0,11,8,16,23,0,0,0,0], target Cover (WeightedBound 431). The accepted conditional `Raw34D1RDC1RAPlan.cover_from_live` requires the five A1 representatives 6,12,14,18,24. The 25^6 physical completions are partitioned by the first A1 query, direct control/sidecycle/triple-sweep certificates, and E/F conjugation. No parent source acceptance is yet claimed.

## Status and exact residual analysis

| A1 code | Source or candidate status | Deterministic cap300 rows | FAR4 | additional FAR5 | additional FAR6 | pump | manual | ordinary bound |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 6 | new complete candidate | 257 | 187 | 9 | 26 | 34 | 1 | 143 |
| 12 | [source accepted 46249373386](https://github.com/FlareZ123/bb6/actions/runs/46249373386) | — | — | — | — | — | — | ≤431 |
| 14 | [source accepted 46249845765](https://github.com/FlareZ123/bb6/actions/runs/46249845765) | — | — | — | — | — | — | ≤431 |
| 18 | new complete candidate | 1025 | 984 | 19 | 15 | 6 | 1 | 151 |
| 24 | new complete candidate | 258 | 244 | 8 | 4 | 2 | 0 | 97 |

The 42 periodic-word pump candidates in `c1ra-growth-auto-bank.json.gz.b64` (SHA256 of decompressed JSON 18ad7d0e4f95a9465e9a0cd343411c3b6b85205ba9f5b18367ec4f56799991db) passed all 42 `decide +kernel` checks with exact copied checker definitions from Agent46AutoPump and zipper/table primitives in Lean 4.36.0-rc2. Discovery adapted Agent48's `im-results/agent48-raw139-f1-oneLA/autopump.py` (codes converted to its native packed transitions; nonempty output sweep blocks; exact a/b duration sums); no new trusted checker.

## Two non-affine residuals

* `Agent23C1RACounter.lean` codes [21,6,22,0,11,8,16,23,19,18,2,10]. At blank step 26 state D scans the right blank with zipper left prefix 01011001. Each logical bit is encoded as 011 (zero) or 001 (one), nearest-first. The exact return increments the finite little-endian bit word, extending it at overflow. Nine fixed steps enter the scan; each carried one consumes three forward and three reverse steps; terminal costs 15 (zero) or 17 (overflow). Thus the return takes 24+6k or 26+6k transitions for k carried ones. The induction is on an arbitrary finite bit list and proves all-time recurrence, independent of sampling.
* `Agent23C1RAUnary.lean` codes [21,18,22,15,11,8,16,23,18,19,0,3]. Blank step 19 reaches (a,b,c)=(4,1,0) with D at a zero, left zipper 0 1^a 0 1^b and right 1^c. Exact transitions: (a,1,c)→(a−2,1,c+3) for a≥5, cost 2a+9; (a,2,c)→(a,1,c+3) for a≥5, cost 2a+23; (3,1,c)→(c+3,2,0), cost c+11; (4,1,c)→(c+7,1,0), cost c+39. Invariant b=1 with a≥3 and c≥3 if a=3, or b=2 with a≥5, is preserved. The section orbit has strictly positive cost indefinitely. Both manual recurrence proofs passed local Lean kernel checks with standard axioms propext and Quot.sound.

The original-source adapters `never_of_growth` and exact table-match integration are in commits ef8e7c3e and 3112e3c8. Source parent batch [46272104623](https://github.com/FlareZ123/bb6/actions/runs/46272104623) reuses the two accepted child imports and generates 6/18/24 at cap300, composes `BB6.Agent23Raw34D1RDC1RA.cover`, and checks original source and axioms. This is a candidate whole-parent result until the batch passes.

## Integration

If C1LB and C1RA both pass, combine Live9 and C1RA cover by lifting 431 to 2000; remaining independent C1 live codes become 2,6,12,14,18,20,21,24. No Raw34 or Canonical37 decrement is claimed before the corresponding full parent joins.
