# Raw10 rectangle-33 child D18V12: hard-leaf continuation

Exact child: `Box33D0.child 18 12`, with six unassigned rows and (25^6=244,140,625) compatible completions.

The current deterministic discovery reports 493 final RLE leaves, of which 483 close in the existing RLE bank and 10 remain exact hard tables. The source module `Box33D18V12QuadCounter.lean` proves two of those hard tables by a four-symbol (base-four) counter invariant, parameterized by `b : Bool`. Its `compatible_never` theorem is a source-level proof for each exact table.

The two machine-code tuples (code 0 is the halting transition; code (1+4q+2w+r) encodes a nonhalting transition with next state (q), write bit (w), and right-move bit (r)) are:

- `[8,4,11,24,1,13,18,13,12,0,11,20]` (`b = false`)
- `[8,4,11,24,1,13,18,13,12,0,15,20]` (`b = true`)

Both are exact completions of child `(18,12)`; their E0 row is code 12. The direct source generator previously did not dispatch this child through its known-hard-leaf integration, so the two already-proved leaves were not consumed by the replay. This is now repaired in `replay_cylinder.py` and `replay_direct.py`: the child uses the direct all-completion tree, and the two exact tuples are mapped to `BB6.Agent13.Box33D18V12QuadCounter.compatible_never` with the corresponding Boolean argument.

The two base-four leaves are mapped into the direct generator. Run [46283104282](https://github.com/FlareZ123/bb6/actions/runs/46283104282) then applied the existing run-summary fallback to the other eight hard leaves: two additional candidate certificates were found, leaving the six exact tables below. The run stopped before Lean compilation because six obligations remained; the two run-summary candidates are not yet kernel-accepted.

- [8,24,11,17,1,13,18,13,12,15,4,0]
- [8,24,11,17,1,13,18,13,12,11,4,0]
- [8,15,11,20,1,13,18,13,12,24,8,0]
- [8,15,11,20,1,13,18,13,12,24,4,0]
- [8,24,11,18,1,13,18,3,12,0,4,21]
- [8,9,11,14,1,13,18,3,12,24,4,0]

AutoPump was then integrated into the direct generator. The first search [46284429764](https://github.com/FlareZ123/bb6/actions/runs/46284429764) used trace limit 5,000 and found no certificates for these six. The search now scans ten overlapping 400-state windows across the first 4,000 trace states, with up to 250 candidate solves per window and a 200-step solve limit; run [46285694567](https://github.com/FlareZ123/bb6/actions/runs/46285694567) completed with 0/6 found. A D18V12-specific expanded run-summary profile now uses a 50,000-state cap, additional symmetric/asymmetric parameters, and 256 block parameters (width 2–9, k/c 1–4, period 1–2); other families retain the original search. The combined expanded search run [46286208592](https://github.com/FlareZ123/bb6/actions/runs/46286208592) is queued. The generator records the run-summary, AutoPump, and emitter scripts as provenance inputs. Independent 10,000,000-step simulations of all six exact tables did not halt (computational evidence only); the first four show slow right-frontier growth, while the last two drift left. No full child sourceBound or parent-Cover claim is made until the complete source tree and axiom audit pass.
