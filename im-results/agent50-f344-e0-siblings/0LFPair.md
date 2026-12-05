# Remaining 0LF pair 5522/5598: exact synchronous equivalence and right-sweep reduction

Both tables are encoded by ZeroLFPair.table (false=5522, true=5598); they differ only E1 (1RA versus 1RC), D1 absent. Only D0 enters E, writing 1 immediately to E's right. Consequently E1's choice of A versus C is followed by identical A1/C1. The relation equates tapes and states except A1/C1, and carries the E-right-1 invariant. stepRelated and relatedRun prove synchronous successful-run equivalence for all primitive durations from blank; blankAgreement proves equal definedness. Thus the remaining two leaves are one mathematical obligation, not two independent machines. This is a reduction, NOT a proof of nonhalting.

Use A(l,r) with scanned bit in l, both lists nearest-first; H=1011, I=1111. The source also proves, for arbitrary L,R and n:
- A(0L,H 1^(n+3) 0R) -> A(0^(n+1) I L,H R) in n+12.
- A(0L,H 0 1^(n+4) 0R) -> A(0^(n+3) I L,H R) in n+18.
- A(0000L,H) -> A(0L,H 01111) in 29.
These are valid for either variant and do not touch D1. A rightward sweep transforms a list of ones-runs into a left stack of zero-runs separated by I; then a complicated leftward reorganization starts. The remaining task is closure of the leftward rewrite grammar, not resimulating the pair independently.

Observed A-left-frontier words after prefix 10110 have ones-run lengths [4], [0,6,4], [10,4], [14,4,4], [4,14,4,4,4,4], [0,6,18,4,4,4,4,4], [10,18,4,4,4,4,4], etc. The leading 0,6 transient converts to 10 in 29 steps. A naive grammar allowing arbitrary 10 in the tail is false: [10,10] reaches D1. Rightmost A(H) stack gap observations include even first gap and internal gaps 1,2,4,5,8,9,11,12,15,16 with runs of four or eight ones. These samples are not a proven invariant. Seek a refined run-length transducer; do not infer safety from the samples.

Local Lean 4.36.0-rc2 accepted blankAgreement, push, pushAfterZero, largeBlankPop against copied core, axioms propext and Quot.sound. Source closure gate 47520344791 accepted blankAgreement on original source; rightPass extension gate 47520528045 dispatched. No global decrement claimed.

**Further exact reduction:** rightPass proves the entire rightward scan, for any finite list of run lengths at least 3 and arbitrary left tail. The input after H is a list of runs of n+3 ones separated by single zeros. The output left stack is recursively stack [] L = 0L; stack (n::ns) L = stack ns (0^n I L). Exact cost is sum(n+12). Thus the remaining invariant can work entirely on the run-list / stack encoding rather than primitive right sweeps. Local Lean accepted the general induction. The leftward rewrite remains open.

**Left pop rules:** exact arbitrary-tail identities for both variants (pop1/pop2/pop3): from A(0 I 00 L,H) after 49 steps reach A(L,H 0 1^8); from A(00 I 00 L,H) after 44 reach A(L,H 0 I 0 I); from A(000 I 0000 L,H) after 49 reach A(L,H 00 1^6 0 I). Combining pop1 and pop2 with the rightPass style sweep suggests stack rewrites [1,j] -> [7,j-3] and [2,j] -> [2,2,j-3] for j>=3; check these derivations and the blank boundary explicitly before relying on them. Short adjacent gaps and merged 8-one blocks still need rules. Source closure gate for the pop extensions pending.

**Closed local stack rewrites:** direct primitive reductions rewriteLarge (47), rewriteOne (71), rewriteTwo (75), now in source. In the gap encoding these replace [k] with [3,k-4] (k>=4), [1,j] with [7,j-3] (j>=3), [2,j] with [2,2,j-3] (j>=3). The equalities are for arbitrary unchanged deeper L, so no resampling needed. The cases k=4 or j=3 merge 1-runs; this is precisely where a stronger grammar is required. Source gate for latest extensions dispatched.
