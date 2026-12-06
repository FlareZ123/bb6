# D18V6 hard-leaf return maps

The Raw10 rectangle-33 child (D0=18, E0=6) has 31 hard exact/partial records in the previous direct classification. Existing m0, m2, m25, m26, m27 proofs are source accepted; twenty other records have discovered run-summary candidates but the complete child Cover is not accepted. The m5 proof below is source accepted, and m30 is also source accepted. The paired m8/m9 proof is source accepted; m11 is source accepted; m17 has a local Lean proof and awaits source audit. Do not count the child or global Canonical37 as discharged.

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

`Box33D18V6M5.lean` includes the exact table and projection to BB6Coverage; local Lean 4.36.0-rc2 accepted `never_blank` with propext and Quot.sound, using extracted identical C9Pair and rep definitions. The original source-closure audit [47663780364](https://github.com/FlareZ123/bb6/actions/runs/47663780364) passed at source commit 7c9feead2939459258a564a1d4172e65e31d5ed1. The child replay uses exact table membership, not a local residual number alone.

## m30: same abstract radix counter with E-clearing sweep

Exact table `[8,0,11,14,1,13,18,24,6,17,19,16]`, with A1 the halt. Keep the same C(k,a,w) phase, and replace the low phase by A0 with blank left and right 01 followed by the digit stream. The authentic blank enters L([]) in exactly 10 steps. The abstract successors in the m5 table are unchanged; the respective primitive costs become 12, 8, 4k+14, 4, and 4k+12. The E1 transition clears a unary run leftward, then E0/B0/C0 reconstruct the fixed prefix 01, using one of the erased zeros. Its exact return identity is proved for all positive unary lengths. No A1 visit is needed.

`Box33D18V6M30.lean` checks locally with standard axioms only, including the 10-step blank entry. Original-source audit [47663989156](https://github.com/FlareZ123/bb6/actions/runs/47663989156) passed at source commit 6d30f32eaa20f2d91b34ae5be02f9ef9c1a00b91.

## m8 / m9: one counter proof for a partial cylinder and a slowed variant

m8 = `[8,-1,11,22,1,13,18,13,6,-1,4,21]` has arbitrary A1 and E1 instructions, so its proof covers all 625 completions. m9 = `[8,0,11,22,1,13,18,13,6,21,4,15]` has A1 halt and replaces the F1 step by a three-step excursion through D0/E1 (whenever the left adjacent cell is zero). The exact local proof accepts arbitrary A1 and, in m8, arbitrary E1 as callbacks.

Both use the same low root L(w) as m30; the carry is now K(k,w) = A0 with left 1^(4k+1) and right digit stream w. Both enter L([(1,0)]) in 15 steps. Exact successors:

| From | To | m8 cost | m9 cost |
|---|---|---:|---:|
| L(w) | K(0,w) | 8 | 10 |
| K(k,(0,a)::w) | L(0^k ++ (1,a)::w) | 4k+8 | 4k+8 |
| K(k,(1,1)::w) | K(k+1,w) | 8 | 12 |
| K(k,(1,0)::w) | L(0^k ++ (0,1)::w) | 4k+20 | 4k+20 |

The key general macro clears an arbitrary positive unary left run preceded by a zero, with arbitrary exterior streams. The short and long variants differ only in the cost of the safe F1 excursion. All identities and positive progress have passed local Lean (propext, Quot.sound only); `Box33D18V6M89.lean` supplies the exact source table projections and partial compatibility theorem. Original-source audit [47664565217](https://github.com/FlareZ123/bb6/actions/runs/47664565217) passed at source commit 1f5bb158db9dcf7054318b3fe7c9c74bc5d02f29.

## m11: alternating D/C clearing and two low phases

Exact table `[8,16,11,22,1,13,18,9,6,0,4,21]`, E1 halt. The carry K(k,w) is the same as m8/m9. There are two low phases: L0(w) with right 000 plus digits and L1(w) with right 01 plus digits. The true blank is L0([]).

| From | To | Cost |
|---|---|---:|
| L0(w) | K(0,w) | 7 |
| L1(w) | K(0,w) | 8 |
| K(k,(0,a)::w) | L0(0^k ++ (1,a)::w) | 4k+5 |
| K(k,(1,1)::w) | K(k+1,w) | 8 |
| K(k,(1,0)::w) | L1(0^k ++ (0,1)::w) | 4k+22 |

D/C alternate while clearing a unary left run. The parity of its length decides the return prefix; the odd and even cases are independently proved by induction for arbitrary exterior streams. The last branch has a 13-step exact transition into an even clearing phase. `Box33D18V6M11.lean` locally checks `never_blank` with propext and Quot.sound; original-source audit [47664989589](https://github.com/FlareZ123/bb6/actions/runs/47664989589) passed at source commit 7f05929bbb4521a7bbe303d26810a5fd325a41fe.

## m17: three-cell radix counter

Exact table `[8,8,11,20,1,13,18,21,6,4,0,9]`, F0 halt. Encode digit (b,a) as baa. Low phases L0/L1 have A0, blank left and right prefixes 0000 / 010 respectively, followed by digits. Carry K(k,b,w) has A scanning b, left 1^(3k+2), right digit stream w.

| From | To | Cost |
|---|---|---:|
| L0(w) | K(0,0,w) | 16 |
| L1(w) | K(0,0,w) | 7 |
| K(k,b,(0,a)::w) | L0(0^k ++ (1,a)::w) | 3k+6 |
| K(k,b,(1,1)::w) | K(k+1,1,w) | 3 |
| K(k,b,(1,0)::w) | L1(0^k ++ (0,1)::w) | 3k+15 |

D/F/C erase in blocks of three, with exact exit at either residue 0 or 2. Both A transitions agree; arbitrary carry scan b is allowed. Blank equals L0([]). `Box33D18V6M17.lean` locally checks all exact arbitrary-tail identities and `never_blank` with propext and Quot.sound. Source audit pending.

All six previously missing hard records now have Lean proofs (m17 still awaiting source acceptance); twenty run-summary candidates still need consumption in the complete child replay. No complete D18V6 Cover, Raw10 parent Cover, or global count decrement is claimed.
