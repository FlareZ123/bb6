# Counted arbitrary reverse-gap compiler

Source: [PairedGapReversePlan.lean](PairedGapReversePlan.lean), commit [acc87cea](https://github.com/FlareZ123/bb6/commit/acc87cea11d692691b2d9f19426b26a2cc73ec81), source-closure [47469746229](https://github.com/FlareZ123/bb6/actions/runs/47469746229) passed. This is a local mathematical reduction, not a selected literal decision.

Use X=01, S(a;gs;b)=X^a 1 followed by each X^(g+2)1 in gs and final X^b, G=1S, and M=1001S. Four return forms are A:G, B:G, C:S, marked B:M. For every a>=2, arbitrary positive middle offset list gs, and every reverse gap code, the source compiler produces:

- final phase and head;
- a list of new positive offsets inserted ahead of gs;
- exact consumed terminal reserve d;
- an exact primitive-step count c*sepCost(gs,b)+e, where b is the remaining reserve and sepCost(gs,b)=19+4*b+sum(20+4*g);
- unchanged opaque right exterior.

Code 00011 (offset 0) and 001 X^h 0011 (offset h+1) are both included. There is no bound on h, gs, or the number of reverse gap codes. compileReverse_audit checks a whole reverse sweep; reverseD_audit composes this with the initial left sweep and arbitrary certified inner D exit. The compiler composes reserve/coefficients additively and shifts the affine bias by the reserve consumption and the size of the newly inserted middle list.

Phase action for one reverse gap is A/C parity toggle on odd offsets, identity on even offsets, B→marked, marked→marked. The marked state copies every remaining gap with zero reserve. All long positive gap handling therefore reduces to this finite phase action and explicit arithmetic, with the hard edge being the first insufficient-reserve continuation.

For authentic RD seed A, the early exceptional section has 22 copies of actual gap 3 followed by [2,6]; short-pair elimination gives A, G(6;[];11). Four reverse gap3 blocks are enough to force the first reserve shortage. That edge is not discharged merely by the long-plan theorem.

New targeted obstruction: allowing even one [2,6] repair pair at an arbitrary location does not make the positive prepared grammar closed. Exact integer exploratory evaluation gives RD [2,6,12,7,6] -> [3,2,25,54], tail 119, cost 51903; LB [2,6,4,9,8,6,5] -> [3,2,19,36], tail 166, cost 62197. These are not blank-orbit counterexamples. Actual RD traces instead show a front run of gap 3 followed by large gaps (>=5 after the early repair). Even the latter broad prepared grammar is not closed: RD [3,19,9] -> [5,13,4], tail 93, cost 16518. This rules out a purely minimum-gap language with cutoff 5, but not a phase- or reserve-sensitive invariant.
