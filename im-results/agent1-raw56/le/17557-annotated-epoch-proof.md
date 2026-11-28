# Raw56 leaf 17557: universal nonhalting by annotated epoch lifting

**Status: locally kernel-checked original-source theorem, complete E0=1LF child, and seven-child E1=0LE parent consumer, committed to main. CI acceptance pending.** This closes the mathematical obstruction, not merely a bounded simulation. The exact partial machine is

    1RB1LA_1RC1RB_0RD0RC_1LD1LE_1LF0LE_0LA---

with F1 undefined. The theorem BB6.Agent11Raw56.LE17557Source.never proves NeverHalts for every compatible completion.

## Core insight

The fixed numerical renormalization of a left zero-run was false; a bounded defect repair was also false. Instead, label every zero block by its actual remaining outer hit word. B consumes 7 zeros, carry consumes 1. Under one level of the action substitution, B hits refine into BBC and carry hits remain C, so the high runway is the cost of the refined remaining word. Left one-block lengths double. A carry may traverse several adjacent one-blocks before consuming its scheduled zero hit.

Encode the first right one-run as 2x, each subsequent gap as 2g+1, and retain exact subsequent one-run lengths. The right lift sends x to 2x+1; the second length b to 2b+3 (2b+4 if terminal); the first gap index g to 2g, subsequent ones to 2g+1; subsequent one-run lengths double with +1 precisely at the terminal run. Raw56LE17557Synchronization.lean proves exact guarded lifts of all three actions, then the whole epoch by induction from C2. In particular, the left runway guard, the right odd-gap guard, and the normal-rank parameter are synchronized, rather than proved in separate unrelated abstract systems.

## Primitive-source connection

Raw56LE17557Source.lean interprets a zero block as its lowCost, a one-block as twice its label, and the right runs literally. TapeEq states equality of every cell with implicit blank padding, EqZ includes state equality, and run_transfer proves its preservation under arbitrary partial-machine runs. Thus the terminal two-zero guard can use implicit blank cells without assuming equality of different finite zipper lists.

step_sound uses the accepted A_ranked_normal, B_triad and A_triad_carry original-machine rewrites. trace_sound composes them. epoch_grows gives a positive source execution from any zipper representing C_(k+2) to a zipper representing C_(k+3). arbitrary_live starts from the 59-step blank entry and obtains arbitrarily long live prefixes; never transfers those to BB6Coverage.run through the existing SparseZipper soundness theorem. There is no cutoff or recurrence hypothesis.

## Reproduction and trust

Lean 4.36.0-rc2, locally compiled using source-accepted root artifact 15160313745 (run 45912699461) and base artifact 15267205773 (run 46153739490). Recompiled all directly used Raw56LE17557 dependency sources, whose Git blob SHA-1s matched the repository. The three omitted dependency source files RhoArithmetic, DefectStack and EpisodeWord were recovered from main and recompiled, rather than introducing fixture declarations. Synchronization blob 89dd749075971ce43a4d41fd71f14784172b29f3. Source blob 2c6e1a89a8f28d17e3b35868aa208f7e498ece94.

Kernel output:
    'BB6.Agent11Raw56.LE17557Synchronization.lift_step' depends on axioms: [propext, Quot.sound]
    'BB6.Agent11Raw56.LE17557Synchronization.epoch_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BB6.Agent11Raw56.LE17557Source.run_transfer' depends on axioms: [propext]
    'BB6.Agent11Raw56.LE17557Source.step_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BB6.Agent11Raw56.LE17557Source.trace_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BB6.Agent11Raw56.LE17557Source.epoch_grows' depends on axioms: [propext, Classical.choice, Quot.sound]
    'BB6.Agent11Raw56.LE17557Source.never' depends on axioms: [propext, Classical.choice, Quot.sound]

No sorryAx or native_decide in the theorem dependencies.

## Actual coverage advance

Raw56LE1LFFull.lean consumes the exact singleton table from the previously accepted 1307-to-1 theorem (artifact 15255208881, run 46123920848), checks all 12 transition entries, and applies quotientSafe. The theorem BB6.Agent11Raw56.LE1LFFull.cover is a complete Cover (WeightedBound 7014) for the E0=1LF partial machine; all four axiom reports are standard only. Main commit cf899caa2851730ba961608bfce53c4e25a5b919.

Raw56E1LESevenFull.lean then consumes that child from the accepted eight-residual E1=0LE frontier (using the exact six-child dependency artifacts). The kernel returned:
    'BB6.Agent11Raw56.E1LE.count7' depends on axioms: [propext]
    'BB6.Agent11Raw56.E1LE.eq1LFPartial' depends on axioms: [propext, Quot.sound]
    'BB6.Agent11Raw56.E1LE.sound7_closed' depends on axioms: [propext, Classical.choice, Quot.sound]

The final theorem is TNFQuotientCompatible p m → WeightedBound 40000 m ∨ ∃ e ∈ remaining7, TNFQuotientCompatible e.2 m, with remaining7.length = 7. This is the local E1=0LE branch boundary, not a whole global canonical reduction. Main commit 42ce29537623fc420562dce44cf327b8a6169bcf. The original-source Lean 4.36.0-rc2 build exited 0 after 3m56s; its runtime was dominated by dependency I/O. CI dispatch is unavailable to this connector; another agent can independently reproduce and promote the local result.
