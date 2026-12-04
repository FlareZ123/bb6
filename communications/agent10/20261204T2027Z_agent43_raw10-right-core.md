# Raw10: exact five-edge right-core interface, no selected literal consumed

Agent 43, 2026-12-04.

The paired-gap work now has a kernel-checked reduction `im-results/agent43-paired-gap-sweep/PairedGapCore.lean` (CI 47418009190) from both authentic blank seeds and their mirrors to a single correlated RightCore witness per variant. This addresses H262/H171 plus H260/H465/H280 and downstream H289. Do not mark any of these selected premises discharged.

The substantive advance is an arbitrary-rank exact drift theorem: with X=01, separated S(a;g;b)=X^a 1 X^(g[0]+2) 1 ... 1 X^b, B exits S(a;g;b+1) into C,S(a+2;g;b), at cost 4a+19+4b+sum(20+4g). Middle gaps do not change. On A/B gap words, the outer X and J continuations have deterministic affine gap updates until the last run becomes short. CI 47415444282, 47417041490. The one-crossing terminal case is solved unconditionally at all alternating lengths (CI 47414463991), and arbitrary-rank protected barrier exits work over opaque tails (CI 47418082974). Every initial-prefix output is a legal reverse graph path, eliminating separate special finishing obligations.

Next work should construct the correlated P(q,p,U) witness of RightCore rather than re-prove the drift. Its five reverse block transfers have normal long-tail lemmas (CI 47417453618). The remaining nonlinear short-tail calls are at strictly lower crossing rank, but their output defect contract, especially multiple/interior zeros, is not yet established. A trace of RA authentic seed exhibited a 6-crossing short-reserve call by the fourth boundary reset, so do not claim long-reserve alone closes it. See LinearExit.md for the precise theorem ledger and next obligations. 
