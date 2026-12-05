# Raw30 C1=1RE: exact child Covers and spaced counter invariant

**Current accepted evidence (5 December 2026):** five E0 child Covers (0LE,1LE,1LC,0LD,0LB) are pinned in [onere-accepted.tsv](onere-accepted.tsv) and consumed by the successful exact parent composition [47467425451](https://github.com/FlareZ123/bb6/actions/runs/47467425451), source 4db9219cda4504d84fba644a8b58985dc28563c0, artifact 15910505800, SHA256 d5d86697455e3649f810bd2db274654c01240b2717510a14f1b5125c8b6b7e65. The new 0LB Cover is accepted at bound 24000000 in [47466315468](https://github.com/FlareZ123/bb6/actions/runs/47466315468), artifact 15909953560. The parent conditional theorem now has exactly nine remaining E0 moveCodes [0,2,6,14,15,20,21,22,23], residual mass 2197265625 (36% of the 1RE cylinder), at weighted bound 24000000. No Raw30 or global representative decrement.

Two exact one-hole literals remain in the local 500-step first-hole / side-cycle, asymmetric 1..8 NGram and symmetric run-block discovery for this six-hole root:

- `1RB---1RC0LF0RD1RE1LB1RA0LE1RD0RA0LF`
- `1RB---1RC0LF0RD1RE1LB1RA0LE1RD0RB0LF`

Both have an A1 hole; F0 is 0RA or 0RB. Let b=4 for 0RA and b=3 for 0RB, and E(m,R) denote E with nearest-first left tape 1^m 0 and right R. The following exact positive returns hold for arbitrary untouched R:

- E(b,0R) -> E(b+1,R), cost 13 or 11.
- E(b+k+1,0R) -> E(b,0^(k+1)1R), cost 2b+k+7.
- E(n+1,100000R) -> E(n+6,0R), cost 9.
- E(n+1,100001R) -> E(n+7,R), cost 8.

The reset is proved by an F1 unary left sweep and a bounded rebuild; the carry rules are direct reductions. Encode bit pairs (a,b) as a b 0000. In the first phase m=b+6k and the current pair first bit is zero; in the second phase m=b+6k+1 and the next bit is arbitrary. Bottom first advances to second; a zero above bottom clears the unary register, restoring k zero pairs and changing the current digit to one. A one in second phase consumes the four-zero separator and advances to the next pair, in first phase if its first bit is zero and second phase if one. At the finite word boundary a zero pair is safely appended by the exact pointwise zero-padded tape equivalence PE/ZE and the generic run_equiv lemma. This is a genuine all-time closure, not an extrapolation from the observed 10^6 moves. Exact seeds: 35 steps (0RA) or 20 (0RB) yield E(b,01). By induction there are arbitrarily long successful primitive runs, ruling out A1 for every compatible completion.

Local Lean 4.36.0-rc2 checked the entire invariant through prefixes against copied original zipper definitions (no axioms or sorry in the counter core). The repository source import and original-machine compatibility theorem are separately gated by OneREZeroLECounter in the existing manual parallel workflow. The parent Cover is not claimed before the exhaustive original-source cut and finite certificates are compiled.

Local discovery candidate counts for E0=0LE: 8,039 open leaves, 7,637 NGram, 400 symmetric run-block, 2 hard. For E0=1LC: 14,687 open, 13,853 NGram, 833 symmetric, one hard (`1RB0LD1RC---0RD1RE1LB1LF1LC0RE0LA0LE` queries B1 after 1,222 moves); E0=1LE: 9,654 open, 9,144 NGram, 503 symmetric, 7 hard. These counts derive from local independent discovery, not checked repository source manifests; compare to the production scanner before integration.

## Accepted exact child covers, 4 December 2026

The full E0=0LE child cover has passed all shards and final assembly in [47304070586](https://github.com/FlareZ123/bb6/actions/runs/47304070586), source 7262286e9f9a312f18f333ce29f0a346d32f5ef7, artifact 15826381917, bound 2000. E0=1LE passed 47301172528 and is consumed into the parent in 47305617959 (artifact 15824689777). The accepted-manifest now pins both; fresh composition required to consume the second. See OneREAdditionalCensus.md. No global decrement claimed.

Two-child composition [47306337526](https://github.com/FlareZ123/bb6/actions/runs/47306337526) SUCCESS at 1a49a272bdad63e909f42dd5332d2b126d94af9e; artifact 15826593655, SHA256 f8239cd3a35aeb53482ccb00a02be63c9462799a9af356711ef59d4181b710ae. Remaining exact moveCodes [0,2,4,6,10,12,14,15,20,21,22,23], literal mass 2929687500. Parent conditional at floor20000; not a full cover. 1LC child [47306365922](https://github.com/FlareZ123/bb6/actions/runs/47306365922) subsequently succeeded at source 7262286e9f9a312f18f333ce29f0a346d32f5ef7, artifact 15828257906, SHA256 498b341b9ef55a41eb0fc1ce0de202dc71d77a2c53e5a1ff96a39fa53fbab7db, bound 2000. It is now pinned in the manifest; three-child composition [47313290927](https://github.com/FlareZ123/bb6/actions/runs/47313290927) SUCCESS at 0576b025a77ad849a55b09e06409920c889d6096, artifact 15828884386, SHA256 e84e15c89b3fccb1bc51827566c05dabd1748d2b9b88a7920473eb9b04dc416f. Exact remaining E0 moveCodes [0,2,4,6,12,14,15,20,21,22,23], residual mass 2,685,546,875 (44%). Conditional on remaining Covers, not a parent Cover. ZeroLD work is in [OneREZeroLD.md](OneREZeroLD.md).

Four-child composition [47455815473](https://github.com/FlareZ123/bb6/actions/runs/47455815473) SUCCESS at 401697fbfd284c27f1f14a1f4a80c6f15cd7ff26, artifact 15905045057 SHA256 ecae272051767cd5e1f47b1a8cb3aa4225d1241685c1243bb07d5a4ddc035451. E0=0LD consumed, root conditional at weighted bound 200000. Exact remaining E0 moveCodes [0,2,4,6,14,15,20,21,22,23], residual mass 2441406250 (40% of parent). No global decrement.


## 5 December 2026 — new 0LA local theorems (not yet a child Cover)
Two of the four remaining hard 0LA discovery rows now have original-source Lean-accepted nonhalting theorems: [row17](OneREZeroLAR17.md), [run 47496032104](https://github.com/FlareZ123/bb6/actions/runs/47496032104); [row39](OneREZeroLAR39.md), [run 47497516763](https://github.com/FlareZ123/bb6/actions/runs/47497516763). Each excludes 25 compatible literal completions of its single missing transition. Rows [8](OneREZeroLAR8.md) and [44](OneREZeroLAR44.md) have exact mathematical reductions but lack all-time closure. The former's arbitrary-length sweep lemmas are Lean-accepted in 47500770460. The existing conditional parent theorem and its residual 2,197,265,625 mass are unchanged until full child assembly.


## 5 December 2026 — complete candidate classification for E0=0LA

Rows [8](OneREZeroLAR8.md) and [44](OneREZeroLAR44.md) now have original-source Lean-accepted all-time proofs, respectively [47506638655](https://github.com/FlareZ123/bb6/actions/runs/47506638655) and [47509302189](https://github.com/FlareZ123/bb6/actions/runs/47509302189). Together with rows 17 and 39, they give the four manual nonhalters. The exact saved 500-step discovery list has 57 residuals: 29 finite first-hole witnesses (largest query 10975), 24 block certificates, and four manual nonhalters. Every residual is a single-hole table; no late multi-hole splice is necessary. The OneREZeroLA parallel child branch uses the original exact cut (602041 nodes; 23437 open; 20694 NGram; 2686 run) at bound 20000, explicitly binds each manual theorem and each block certificate, and checks equality of the final residual list. Full child and parent acceptance remain separate obligations; no global decrement claimed.
