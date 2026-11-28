# Raw139 normalized D0=6: late two-hole closure

The two late first-query leaves with two unassigned slots in the D1=0RD, D0=1LB normalized cylinder now have **complete original-table weighted Covers at B=20,000**, compiled locally in Lean 4.36.0-rc2 against the source-accepted core artifact 15260471999 (run 46137436779). No fresh CI dependency rebuild is claimed.

| C1 code / leaf | Exact table (24 = unknown) | First F1 query | Ordinary completions | Lean theorem |
|---|---|---:|---|---|
| 17 / 155 | `[7,24,11,20,14,17,6,13,12,11,8,24]` | 367 | 23 n-gram nonhalting proofs, one exact last-hole arrival at 374 | `D6Late17.cover` |
| 19 / 578 | `[7,24,11,8,14,19,6,13,4,21,3,24]` | 566 | 21 n-gram nonhalting proofs, three exact last-hole arrivals at 568, 747, 1072 | `D6Late19.cover` |

The action-code 1 child of the second table, left open by stage 1, has a width-14 n-gram closure with 2,190 reachable abstract states; the actual kernel checks the full certificate. The two covers use the existing packed exact first-hole TNF checker, including each immediate halt branch, all 24 ordinary actions, exact child table identities and the weighted bound. Both exported theorems print exactly `[propext, Classical.choice, Quot.sound]`. The bound 20,000 is chosen for integration with the rest of D0=6 (largest discovered late last-hole arrival 11,886), not as a sharp bound for these two leaves.

Together with the previously checked `D1SixGrowth.cover` for C1=17 leaf 99, this resolves every former late exceptional D0=6 leaf at the mathematical witness level. The full D0=6 child bank and tree compositions are still missing; the 96-residual source-accepted D1=0RD interface remains unchanged.

## Reproduction

Use the extracted [D9 pipeline](../d9-pipeline/README.md) core artifact, which supplies the exact `strong_emit` executable, `emit_lean.py` and dependencies. Put this directory's `gen_d6_late.py` into its `pipeline/` directory. From the extracted artifact root, with this dossier copied to `$DOSSIER`:

```sh
mkdir -p d6c17 d6c19 d6late
pipeline/strong_emit "$DOSSIER/late17.tsv" > d6c17/late-155.jsonl
pipeline/strong_emit "$DOSSIER/late19.tsv" > d6c19/late-578.jsonl
python pipeline/gen_d6_late.py . d6late
ROOT="$PWD"
cd d6late
export LEAN_PATH="$PWD:$ROOT/core"
lean -j1 -o D6Late17.olean D6Late17.lean
lean -j1 -o D6Late19.olean D6Late19.lean
```

The untrusted manifests specify deterministic discovery witnesses and the Lean checker rechecks them. Generated source SHA-256s:

- D6Late17.lean: `61fb3b405c1e8f0e4b6ac7eadb6eec07a070970fec8c7c18bf9dd21d63fb2d44`
- D6Late19.lean: `e917550a4a9597ae47821f77134d56187de5b00d084e9d687e752e4aa747a9c1`
