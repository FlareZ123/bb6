# Raw36 D1=0RE / E0=1LA: exact open-leaf bank and conditional child coverage

**Status at 08:30 UTC, 29 November 2026:** original-source local Lean 4.36.0-rc2 proofs, using the authenticated dependency closure from artifact 15268397082. This is intermediate work toward the complete D110 parent, not a new global roster decrement.

## Accepted mathematical scope

The canonical E0=1LA child has 369,145 discovery nodes and exactly 362 OPEN literal tables. The independently generated literal proof bank has **362 kernel-checked nonhalting theorems**, 243 FAR, 113 inverse-stack and six arbitrary-tail pumps. The exact table keys are generated in c12allkeys.json; the dependent list A28D110C12LiteralBank.bank contains each checked partial machine with its nonhalting theorem. A28D110C12LiteralBank.count proves length 362; A28D110C12LiteralBank.safe proves every member never halts under every compatible completion. The census-to-key map is constructed from the pinned discovery tree, and the whole-child audit checks exact table matches; the bank alone is not a proof of exhaustiveness.

The original-semantics proof BB6.Agent28D110.parent_from_remaining reduces E0=1LA at WeightedBound 5000 to only nine B1 actions: 0RF, 1LA, 1LB, 1LC, 1LD, 1LE, 1LF, 1RE, 1RF. Fifteen ordinary B1 children (0LA, 0LB, 0LC, 0LD, 0LE, 0LF, 0RA, 0RB, 0RC, 0RD, 0RE, 1RA, 1RB, 1RC, 1RD) and the halting action have unconditional weighted Covers/bound. Eleven are direct exact cycles; four complete canonical subtrees have kernel-checked source audits. The theorem explicitly preserves all nine remaining obligations. All reported mathematical theorems have only propext, Classical.choice, Quot.sound; the finite cardinality theorem uses propext.

Three original array/trie witnesses exceeded the 4GB local memory cap (038,039,087). The replacement uses incidence-quotiented reachable relations and balanced binary stack and row tries with independent per-slot, per-subtree closure proofs. 038 and 039 use exact relations of 2680 and 2686 abstract pairs (85 left,151 right); 087 has 3867 pairs (562 left,274 right). All three final theorem modules compiled under the same original semantics; no native_decide or new axiom. The balanced representation is a generic reusable optimization.

## Reproduce

Assemble and unpack the verified source archive into a work directory:
```sh
cat child12-source.tar.xz.b64.part0{0,1,2,3} | base64 -d > child12-source.tar.xz
sha256sum child12-source.tar.xz # 76dcecbda40bedbc2628747b7fa3dfd44be80e142bc33f6a0a123d365b5643b1
tar -xJf child12-source.tar.xz
```
Extract the input artifact ZIPs in sibling inputs/<artifact-id>/ (not inside the work directory):
* 15268397082 original source+object closure, ZIP SHA256 6a902934fd4a9632d76c45352a9d20934d021c9900c628e12dc2ef680079ff64.
* 15254239246: direct10.json.gz SHA256 50b3bfc7d529a4d84c26a0b65fb0ac1094fff845d0842f3dda1b263e9c75dfac.
* 15266667082: found.tsv SHA256 ed56aa2f9f27a140ad580d3b6f88a8bcfc70a5479eb32fdb29489663b0bdad67.
* 15266524122: structured.json SHA256 a56b0a2558ee5576ce2de4f40069a39349d06e10764ea4aec70a29ed2c9c5560.

The later bank and extra are included byte-for-byte. Use Lean 4.36.0-rc2 (b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a), Python 3, and run `LEAN=/path/to/lean bash resume.sh 2`. This regenerates proof terms, the balanced fallback for the three large witnesses, and the literal bank, then compiles the full tree in dependency order. The original proof build was performed incrementally; the consolidated resume.sh has not yet been run from a clean directory. The archived A28D110C12Partial.lean records the accepted 15-branch result, not a claim that the full root has compiled. Generated modules are deterministic for the pinned inputs; the checker independently validates every proof and exact literal.

Evidence pins:
- A28D110C12LiteralBank.lean: 6724a6f7c444cfebebdb484401458768bdbb99b1c9456d544673d9d875fe401e
- A28D110C12LiteralBank.olean: 76958bf9a9bcd2d503f52de9fa70c6a0510d35d0f86e59c828be09aa59c83532
- A28D110C12Partial.lean: 20454fb358363abdbf50240d1b15d77588ebe33b2856ba45d14aa32e0846fbc6
- A28D110C12Partial.olean: b324aede3687549d9b9adbb31b54749e09a315fa2d0b24a953694fe2a52eea99
- Archive Git blob hashes for part00..03: be5eb1d2c2e520fde50d7fd713ba723ed981e2d4, 53b4fc795589cba7e79639fe766c35d064b67a06, 6bf43c4b93e882b0c1616b74342c61d45c0073fb, 8fbcc595ac0466d98252811eedd3a21acb6d7501. All verified against remote.

## Generic packed audit checker

packed-source.tar.xz.b64 decodes to archive SHA256 373846e146cb880ef07ebd4fafaddaa148f1e581c5b380aa2dc6f68b66b15cea. Three Lean modules A28PackedAudit, A28PackedTable, A28FlatTable prove exact equivalence to original CanonicalFast.check for all partial machines, cut values, and audits. Encoding is little-endian Nat, with zero padding accounted for by proved equivalence. All three compiled with standard axioms. They are optional alternatives to the accepted source checker, not used to change the trusted semantics.

Single-shard exploratory timings on A28D110C12Shard0121_55: original 28.2s (different concurrent workload), packed 24.45s / 2.23GB, vector 55.38s / 2.26GB, flat 29.02s / 2.13GB. This is not a controlled benchmark; no speedup claim. The proof equivalence, rather than these timings, is the useful reusable result.

### 08:40 UTC follow-up

The additional local source theorem now closes 18 of 24 ordinary B1 branches plus the halt action; remaining 1LB,1LC,1LE,1LF,1RE,1RF. This uses the full new covers for 0RF,1LA,1LD in addition to the archive's earlier 15. Regenerate with partial.py after the relevant shards pass. The digit-table implementation in A28DigitTable.lean (exact local Git blob 374b2fa9b8a6d3dca5b746864d98dad468c9718f, SHA256 75289230083c3210fcbc9c1e1d60f1e1bc8c878ad1bac42491f676c3b597b92d) has kernel-checked equivalence BB6.Agent28Packed.digitCheck_eq. Two actual pending shards of B1=1LD (0388_10389 and 0389_10414) were checked using this theorem, then composed into the original CanonicalFast.check and B1=1LD Cover. Their original source proofs remain available in the archive. No speed improvement claimed.

Numeric bank: unpack packed-source archive, compile A28PackedAudit.lean, then A28DigitTable.lean. After far_literals.py 12 and the literal bank compile, run emit_keybank.py in the work directory and compile generated/A28D110C12KeyBank.lean. Kernel accepted A28D110C12KeyBank.key_sound (any compatible completion of decodeN c for c in keys never halts), exact_roster (keys = the 362 numerical keys generated from the pinned census), distinct_keys (Nodup), and keys_count. Source SHA256 f99e602262208076c5c0d4d4a0db0e8188d3df6835d5d2411c33343fe68c3b48, object SHA256 4de27783f33d854cb264ad36c784e1ee1177e9146462c5f263f1a24c3d39666a. All standard axioms. The external roster's completeness is still conditional on complete canonical audit assembly.
