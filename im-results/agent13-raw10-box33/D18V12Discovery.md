# Raw10 rectangle-33 child D18V12: hard-leaf continuation

Exact child: `Box33D0.child 18 12`, with six unassigned rows and (25^6=244,140,625) compatible completions.

The current deterministic discovery reports 493 final RLE leaves, of which 483 close in the existing RLE bank and 10 remain exact hard tables. The source module `Box33D18V12QuadCounter.lean` proves two of those hard tables by a four-symbol (base-four) counter invariant, parameterized by `b : Bool`. Its `compatible_never` theorem is a source-level proof for each exact table.

The two machine-code tuples (code 0 is the halting transition; code (1+4q+2w+r) encodes a nonhalting transition with next state (q), write bit (w), and right-move bit (r)) are:

- `[8,4,11,24,1,13,18,13,12,0,11,20]` (`b = false`)
- `[8,4,11,24,1,13,18,13,12,0,15,20]` (`b = true`)

Both are exact completions of child `(18,12)`; their E0 row is code 12. The direct source generator previously did not dispatch this child through its known-hard-leaf integration, so the two already-proved leaves were not consumed by the replay. This is now repaired in `replay_cylinder.py` and `replay_direct.py`: the child uses the direct all-completion tree, and the two exact tuples are mapped to `BB6.Agent13.Box33D18V12QuadCounter.compatible_never` with the corresponding Boolean argument.

The other eight hard residuals are still open. The direct generator's existing `auto_run_summary.js` fallback will now be applied to those residuals; no full child `sourceBound` or parent-Cover claim is made until the complete source tree and axiom audit pass. The next useful action is to run the source generator once, inspect its exact unresolved set if the AutoPump/block summary cannot close all eight, and derive new source certificates for those tables.
