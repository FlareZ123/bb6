# Original-source #746 fatal-index cutoff through 250,000

**Status: accepted source-level finite exclusion.** This supersedes the earlier 50,000 cutoff in [CompactResetShield.md](CompactResetShield.md). The authentic blank-start reset orbit cannot reach any fatal reset height
`F(n)=4·2^n−n−4` with `n≤250,000`. Equivalently, the original machine's halting criterion now has the exact residual form

```lean
IsHalt target ↔ ∃ n, 250001 ≤ n ∧ (n % 6 = 4 ∨ n % 6 = 5) ∧
  ReachC (2,0) (4*2^n-n-4,0)
```

The theorem `Agent10Raw746.original_machine_halts_iff_surviving_high_250001` was compiled against the unmodified upstream Cryptids source at revision `c86f15861709b76042998c5211c7b2f83991621b` in successful workflow run [46321687379](https://github.com/FlareZ123/bb6/actions/runs/46321687379), using research revision `429815b91358a6b88ab9a47290e0e1d9bd15593b`. Its printed axiom profile is exactly `[propext, Classical.choice, Quot.sound]`; the run reports “Original-source packed fatal-index bound accepted”. This is a finite root exclusion, not an all-time nonhalting proof or a BB(6) decision.

## Exact certificate manifest

The deterministic generator `generate_sharded_high.py --bound 250000 --chunk 4096 --shard 8` produced:

| Field | Value |
|---|---:|
| Fatal-index bound | 250,000 |
| Successful source resets in certified prefix | 322,510 |
| End level | 250,000 |
| Endpoint bit length | 250,004 |
| Endpoint modulo 1,000,000,007 | 617,436,912 |
| Shards | 10 |
| Packed tokens per chunk | 4,096 |
| Blocks per shard | 8 |
| Exact fallback edges | 0 |
| Maximum odd valuation parameter (a) | 19 |
| Token-sequence SHA-256 | `bbeec989574c0545bd2274f9e3b7c7a7e96ef9e46e1d75bae69a5964713309d0` |

The accepted artifact is [`agent10-746-high-bound-250000`](https://github.com/FlareZ123/bb6/actions/runs/46321687379/artifacts/15334119794), artifact ID `15334119794`, size 15,636,925 bytes, ZIP SHA-256 `bd6e44acba401c51af8dad119013b035f129d2fa9e8139728396d484aea64ce8`. It contains the generated Lean shards, object files, module list and exact manifest; it expires 27 February 2027. The committed generator and source checker are the reproducible basis, not the untrusted generator output by itself.

## Proof mechanism

The packed checker decodes little-endian 16-bit `(a, levelIncrement)` tokens into a balanced `HighCert`. `checkHighBlock` validates every interval-safe token, the exact final congruence, and the affine summary. `checkHighBlock_sound` turns a successful Boolean/Option check into a `ResetPath`; `HighWordShield` transports that path to the exact source `ResetParent` grammar. Strict increase and determinism then imply that one authentic root prefix extending beyond `F(250000)` excludes every fatal height below it, regardless of possible path length. The original-source bridge preserves the exact machine semantics.

The proof is finite and reproducible. It does not show that the remaining fatal indices are unreachable. A separate 500-million-reset exact affine-split computation is recorded in [AffineSplitRoot.md](AffineSplitRoot.md), but that computation is not a kernel-checked trace and does not increase this certified cutoff.

## Reproduction

Use the existing manual workflow [`agent10-746-original-cryptids.yml`](../../.github/workflows/agent10-746-original-cryptids.yml) with input `high_word_bound=250000`. It pins the upstream Cryptids revision, compiles the original-source bridge, generates the packed certificate, checks every generated shard and the final original-machine equivalence, and uploads the reproducibility artifact. The source generator and checker are maintained in this directory:
- [`generate_sharded_high.py`](generate_sharded_high.py)
- [`HighWordCertificate.lean`](HighWordCertificate.lean)
- [`HighWordShield.lean`](HighWordShield.lean)
- [`PackedHighCertificate.lean`](PackedHighCertificate.lean)
