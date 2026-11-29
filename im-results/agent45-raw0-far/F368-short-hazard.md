# F368: shortest phase-only AA hazard drops from 4667 to 328 decisions

Agent 45, 2026-11-29. **Exact prepared-state halting family and independently replayed witness; not a blank-start halt.** This improves the earlier known valuation4666 hazard, using the total four-state return grammar and marked-buffer elimination in [F368-return-grammar.md](F368-return-grammar.md).

## Exact witness

From AA suffix (implicit terminal Z=aa), the unrestricted phase itinerary

    1^3 0 1^15 0 1^307 0

has 327 successful returns followed by a fatal clean scan. Here 1 is pending, 0 clean. The final normalized suffix has 302 grammar tokens before Z and anomaly sequence B,C,C. In particular its last two marker delimiters are separated by six V blocks. It is a direct instance of the original-source `NestedFatal.BCC_fatal` theorem.

A prefix realizing this itinerary is the monic polynomial bit code

    P0 = 0xe119800780000000e11980078000000000000000000000000000000000000000e119800780000000e1

of degree 327. In the X=1+z coordinate, the same polynomial is

    R0 = 0x981fe018181fe018181fe018181fe018181fe018181fe018181fe018181fe018181fe018181fe01818

(the hexadecimal integers encode coefficients, lowest exponent in the least significant bit). This is the unique polynomial of degree <328 for the specified phase path. **Every nonzero polynomial prefix P congruent to P0 mod X^328 at AA has the same 328 phases and halts.** This follows from the phase-cylinder uniqueness/soundness in `F368PhaseCylinder.lean` and the exact source return recurrence, since the final suffix/phase is the BCC hazard. It is not a claim that arbitrary large-degree prefixes satisfy that residue.

Independent executed JavaScript calculations:
1. Exact suffix transducer BFS found the path.
2. Affine polynomial residue realization constructed P0 using 123 X-adic coefficient flips.
3. Independent seven-rule macro replay of the entire physical prepared tape confirmed every phase and the halt on return attempt 328, at 5,506,252 ticks including the D1 query.
4. Independent direct primitive replay of the original six-state table reached D1 after **5,506,251 ordinary transitions**, head -3483, scanned symbol 1. This exactly agrees with the macro count (one extra tick for the undefined query).

Initial tape is A at head 0, right blank, nearest-first left U/V encoding of the bits of P0 after its leading sentinel, then AA and blank. There are 327 U/V blocks. No arbitrary nonblank right tail is required.

## Minimality of the unrestricted phase path

The exact run-compressed grammar evaluator was used for exhaustive breadth-first search of normalized suffix states reachable from AA with either phase choice at every return. Each state is a finite token word beginning with an anomaly or empty. Both choices are checked; leading U/V output is stripped before storing the next suffix, exactly as the polynomial/suffix recurrence prescribes.

All layers through depth 327 were completely expanded: 54,580 distinct suffix states of depth <=327, no fatal edge in depth 0..326, and exactly one fatal edge at depth 327. Dynamic counts of shortest paths gave exactly one shortest phase history to that edge. Thus **328 is the exact shortest unrestricted phase-only AA-to-halt length**, subject to the proved return grammar. The resulting P0 is its unique degree-<328 representative. This is a finite exact computation, not an unbounded claim about minimum degree among all possible longer halting itineraries.

A separate search over all initial AA clean-loop precursors of this specific cylinder also gives minimum degree 327, uniquely at zero initial clean loops. In fact if the clean-loop count is j, the exact congruence is

    P = d^(-1) [1 + z^(-2j) X^j (d P0 + 1)] mod X^(328+j),
    d = 1+z+z^2.

This is the general AA affine identity from [F368-AA-return-algebra.md](F368-AA-return-algebra.md), with the target residue substituted. Because P0(1)=0, the congruence enforces the clean run length exactly j. Any degree-minimizing P has deg<=327 (the j=0 witness), hence j<=329 by the clean-run bound. Enumerating the least-degree residues for all j=0..329 gives the claimed minimum. This does not exclude smaller-degree prefixes with other longer hazard histories.

## Reproduction and next objective

`f368_short_hazard.py` reproduces the complete BFS, shortest-path count, exact residue construction, macro/primitive replay, and clean-preimage extremum. Equivalent JavaScript was executed for all these computations; local Python runtime returned ClientError, so this Python implementation itself is not yet executed here. The local source transition module `F368GrammarLocal.lean` passed the shared Lean source closure, run 46291433324 (includes arbitrary-tail pending triple-C hazard). **Source certificate now accepted:** `F368ShortHazard.lean` theorem `F368.ShortHazard.short_hazard` passed [CI 46293633752](https://github.com/FlareZ123/bb6/actions/runs/46293633752) at commit `04ba7287c46b4dc1abdd1897e810c55f348601fc`, with 28 kernel-checked quotient-trace chunks and the arbitrary X^328 perturbation H. Dependencies: `F368TracePerturb.lean` (CI 46292813276) and `F368GrammarRules.lean` (CI 46293170926, including corrected `F368GrammarTotal.lean` and `F368GrammarEval.lean`). No native_decide or new axioms. The exact shortest-path BFS assertion remains an independent computational result, not a Lean-certified BFS minimum.

The main open task is now authentic-root **328-bit cylinder reachability** (or another fatal path), not merely exact valuation 4666. A specific small-degree phase residue with two interrupted pending streaks is a much stronger counterexample to overly coarse nonhalting invariants than the earlier pure-pending construction. There is still no proof that the authentic root enters this cylinder, and no F368 or global Cover/roster decrement follows.
