# D18V6 hard-leaf return maps

The Raw10 rectangle-33 child (D0=18, E0=6) has 31 hard exact/partial records in the previous direct classification. Existing m0, m2, m25, m26, m27 proofs are source accepted; twenty other records have discovered run-summary candidates but the complete child Cover is not accepted. The new m5 proof below is checked locally against the literal relative-stream step semantics. Its repository source bridge requires the shared source-closure audit. Do not count the child or global Canonical37 as discharged.

## m5: four-cell radix counter

Exact encoded table `[8,1,11,24,1,13,18,24,6,0,3,16]`, with E1 the halt. A low configuration L(w) is A0, blank left, right stream 0 followed by a finite list w of four-cell digits baaa, with blank tail. A carry C(k,a,w) is D scanning a, left 1^(4k+2), right aa followed by the same digit encoding of w.

The exact positive-length primitive-step transitions are:

| From | To | Steps |
|---|---|---:|
| L((0,a)::w) | L((1,a)::w) | 8 |
| L((1,a)::w) | C(0,a,w) | 7 |
| C(k,0,w) | L(0^k ++ (0,1)::w) | 4k+11 |
| C(k,1,(1,a)::w) | C(k+1,a,w) | 4 |
| C(k,1,(0,a)::w) | L(0^(k+1) ++ (1,a)::w) | 4k+9 |

Here 0 denotes the zero digit (0,0), not one tape bit. The empty list can always be replaced by one zero digit without changing the stream. The clearing sweep is proved for arbitrary unary length; all other steps are exact identities on arbitrary encoded tails. The blank configuration equals L([]), so strong induction on a hypothetical finite halt proves nonhalting. No bound on carry length or simulation horizon is needed. In low mode this is radix-four increment with digit value 2a+b.

`Box33D18V6M5.lean` includes the exact table and projection to BB6Coverage; local Lean 4.36.0-rc2 accepted `never_blank` with propext and Quot.sound, using extracted identical C9Pair and rep definitions. The original source-closure audit is pending. The child replay uses exact table membership, not a local residual number alone.

Remaining candidates after m5 acceptance: m8 (partial), m9, m11, m17, m30. No complete D18V6 Cover, Raw10 parent Cover, or global count decrement is claimed.
