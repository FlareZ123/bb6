# Raw10 rectangle-33 child D18V12: hard-leaf continuation

Exact child: `Box33D0.child 18 12`, with six unassigned rows and (25^6=244,140,625) compatible completions.

The current deterministic discovery reports 493 final RLE leaves, of which 483 close in the existing RLE bank and 10 remain exact hard tables. The source module `Box33D18V12QuadCounter.lean` proves two of those hard tables by a four-symbol (base-four) counter invariant, parameterized by `b : Bool`. Its `compatible_never` theorem is a source-level proof for each exact table.

The two machine-code tuples (code 0 is the halting transition; code (1+4q+2w+r) encodes a nonhalting transition with next state (q), write bit (w), and right-move bit (r)) are:

- `[8,4,11,24,1,13,18,13,12,0,11,20]` (`b = false`)
- `[8,4,11,24,1,13,18,13,12,0,15,20]` (`b = true`)

Both are exact completions of child `(18,12)`; their E0 row is code 12. The direct source generator previously did not dispatch this child through its known-hard-leaf integration, so the two already-proved leaves were not consumed by the replay. This is now repaired in `replay_cylinder.py` and `replay_direct.py`: the child uses the direct all-completion tree, and the two exact tuples are mapped to `BB6.Agent13.Box33D18V12QuadCounter.compatible_never` with the corresponding Boolean argument.

The two base-four leaves are mapped into the direct generator. The original run-summary fallback [46283104282](https://github.com/FlareZ123/bb6/actions/runs/46283104282) found two additional candidate certificates among the other eight hard leaves. The D18V12-specific expanded run-summary profile in [46286208592](https://github.com/FlareZ123/bb6/actions/runs/46286208592) increased the search cap to 50,000, added symmetric/asymmetric parameters, and searched 256 block parameters. It found a third candidate certificate, leaving five exact unresolved tables. The run stopped before Lean compilation because five obligations remained; all three run-summary candidates are therefore not yet kernel-accepted.

- [8,24,11,17,1,13,18,13,12,15,4,0]
- [8,24,11,17,1,13,18,13,12,11,4,0]
- [8,15,11,20,1,13,18,13,12,24,8,0]
- [8,15,11,20,1,13,18,13,12,24,4,0]
- [8,24,11,18,1,13,18,3,12,0,4,21]

AutoPump was integrated into the direct generator. The initial search [46284429764](https://github.com/FlareZ123/bb6/actions/runs/46284429764) (trace limit 5,000) and later-window search [46285694567](https://github.com/FlareZ123/bb6/actions/runs/46285694567) (ten windows across the first 4,000 states) both found 0 certificates. A longer-trace search [46286934722](https://github.com/FlareZ123/bb6/actions/runs/46286934722) used 100,000-step traces and windows at 0, 4k, 8k, 16k, 32k, 64k and 80k, with up to 250 candidate solves per window and solve limit 200; it also found 0/5 certificates.

Independent 10,000,000-step simulations of all six original hard tables did not halt (computational evidence only); the first four showed slow right-frontier growth, while the last two drifted left. No full child sourceBound or parent-Cover claim is made until the complete source tree and axiom audit pass.

## 2026-11-30 — all five remaining symbolic leaves locally kernel-checked

The four first tables in the list above are certified simultaneously by `Box33D18V12CounterFamily.compatible_never`. Their packet widths are 2, 2, 3, 4 and radices 3, 3, 4, 4. The invariant is a finite digit word with implicit zeros at infinity; maximal digits propagate carry and the first nonmaximal digit increases while the preceding digits reset. Positive macro progress and strong induction on the hypothetical halt time give nonhalting. Commit a1781b03c45eabec1fb93bef057c15b67e49278e repairs the exact source projection (the local table's step semantics were already correct).

The fifth table is certified by `Box33D18V12LeftCounter.compatible_never`, using the 38-state DFA and 246 reachable input/transducer/output product states in `Box33D18V12Transducer.lean`. The eight-state transducer acts on a finite word followed by eight blank bits; the checked product relation gives the next accepted word, and the exact positive-length machine macros implement that relation. Commit 0684ff4f36a00816d0181ebdb9b35d712c72ec19 repairs the source projection. The B1 row is 0RE, code 18.

Both exact committed Lean files were compiled locally with Lean 4.36.0-rc2 against the existing accepted D17V21 dependency artifact. Their blob hashes are respectively c202ea24f30c8cd1f099d88910f6263c887c4b0a and b718d0838f649213cbe6059d402a7b290225ffca. Axiom reports: counter family [propext, Quot.sound]; left counter [propext, Classical.choice, Quot.sound]. No sorryAx or compiler evaluation axiom. The existing replay_direct.py attaches all five exact leaves by checked partial-table equality.

A fresh complete cylinder run (raw_id 18,12,1000000) was dispatched as [46332746674](https://github.com/FlareZ123/bb6/actions/runs/46332746674). It must check the three automatically discovered witnesses and every tree branch; until successful, no full cylinder bound or parent Cover is asserted.
