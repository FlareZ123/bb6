# Fibre-congruence quotient of stack-graph invariants

[FibreQuotient.lean](FibreQuotient.lean) gives two generic Lean theorems independent of finite encodings and of the discovery algorithm. `left_closed` and `right_closed` compile under Lean 4.36.0-rc2 with only propext.

Let a stack graph have a blank summary, a deterministic push map, and incoming edges recording possible predecessor summaries and popped bits. A two-stack invariant is a relation I(q,a,l,r) on control state, scanned symbol and the two summaries. Its closure is exactly the push-edge condition and the universal successor condition for every possible incoming pop edge.

A left quotient f preserves closure if it maps the blank summary to the new blank, commutes with both pushes, gives exactly the image of original edges, and is constant on relation fibres: f(x)=f(y) implies I(q,a,x,r) iff I(q,a,y,r). The quotient invariant is the image relation. The crucial case is moving left: an incoming edge of the quotient may arise at a different representative y of the current class. Fibre equality permits transferring membership from x to y, so closure of the original relation supplies the successor for that edge. Determinism of the machine transition identifies the same move. The right quotient is symmetric.

Thus merging only equal relation fibres and refining to push congruence is a sufficient exact compression. An arbitrary union of unlike fibres is not covered by this theorem. In finite graphs use partition refinement on (current class, class of push0, class of push1), then quotient edges and relation; repeating on both sides can further compress. The generator in raw132-packed-tools.tar.gz implements that procedure and independently checks the output through FastBiDFA. The generic proof is a separate mathematical justification, not an import adapter to the existing Boolean checker. The latter was used for the actual hard-leaf proofs, reducing 2150→670 and 9265→211 state pairs. See RFLE.md.

This result improves certificate scalability; it does not imply existence of a finite invariant for every nonhalting machine.
