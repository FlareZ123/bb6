# Raw30 C1=0LD / D1=1RE: final discovery leaf

Table `1RB0LE_1RC0RF_0RD0LD_1LB1RE_1LA0LC_0RA---`, where F1 is the sole hole.

The blank run admits a finite **joint two-stack inductive certificate**, not a bounded-time simulation. Each stack summary records the current incomplete one/zero run pair, with lengths capped at five; completed pairs are grouped by their two lengths, with consecutive equal pairs counted up to a threshold then modulo a period. Retain the nearest four groups on the right, and nearest three on the left. Left repetition threshold/period = 2/1, right = 4/2. A symmetric 4/4/2 version closed at 19,786 joint states; the asymmetric version closes at 8,185 with 133 left and 556 right summary states.

For each abstract configuration record the allowed (state, scanned bit, left summary, right summary). Each graph edge is labelled with the pushed bit and source summary, and indexed by destination. Start with blank state 0, bit 0, both summaries zero and zero self-loops. On a move, add the appropriate push edge and all successors from the opposite stack's incoming edges, revisiting earlier rows whenever a new incoming edge is discovered. The completed finite fixed point contains no hole.

Soundness: induct on the concrete run, using the abstract row and a graph path for each finite tape stack read from far blank toward the head. Pushing extends a path along the recorded edge; popping uses an existing incoming edge (or the zero self-loop on an empty stack). Every such successor is in the relation. Thus no concrete execution reaches F1, regardless of its completion. The JS checker independently tests each row against the final graph, not the discovery queue.

Reproduce: `node pair-run-certificate.js --json > pair-run.json`. The adapter `emit_pair_run.py pair-run.json` independently checks the deterministic witness and emits a source module for the existing MaskBiDFA checker. The generic checker was accepted previously; **the generated Raw30 module still requires Lean acceptance**. This does not yet close D1=1RE's canonical Cover, nor decrease the accepted global roster.

