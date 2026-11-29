# Experimental Raw55 extension: add E1=0LB and E1=0RF

Status: **unvalidated candidate**. The RA/RE/LC/RD1 base is the separately documented accepted-subset route in `Raw55AcceptedSubset.md`. The LB and RF branch Covers have not yet passed an original-source CI gate in this invocation.

The candidate module `Raw55SiblingProgressAcceptedPlusLBRF.lean` adds:
- E1=0LB, with 8 exact residual matches and proposed bound 55,000;
- E1=0RF, with 14 exact residual matches and proposed bound 7,014.

The finite composition is expected to remove 22 additional leaves from the accepted four-branch residual list, changing 241 to 219 five-hole residual Covers. The corresponding Canonical37 graft is `Raw55Canonical37GraftAcceptedPlusLBRF.lean`, with a proposed 255-entry global roster (36 unchanged +219).

These counts are kernel-checkable `by decide` statements in the module, but they are not evidence of source acceptance until the generated LB/RF branch Covers and the combined composition compile under pinned Lean 4.36.0-rc2 and pass the axiom audit. Do not use the 219/255 figures as accepted results yet.

The proposed mass identity is (219\cdot25^5 + 406\cdot25^5 = 25^7), corresponding to 64.96% of the Raw55 parent completion mass removed if the complete five-hole frontier and all six branch Covers are source-accepted.

The corresponding global module `Raw55Canonical37GraftAcceptedPlusLBRF.lean` also states `conditional_exact_at_champion`: if all 255 residual Covers are discharged, exact BB(6) follows from the champion lower bound. This remains a conditional, unvalidated candidate.
