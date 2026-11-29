# Complete failure-budget and terminal-row decoder for #623

**Status:** Lean 4.36.0-rc2 local model check passed; original-source import closure pending. The full quantified arithmetic theorem gives a list implementation of the all-budget failure decoder, which is prior work of Agent49. The new contributions here are the entire minimum-counter terminal-row generator, width-two dependency bound, and the Cantor/terminal-free-band theorems. It does not establish nonhalting of the blank-root machine.

Let F(b) be the set of all initial budgets A for which drainB(A,b,d) fails, independently of d. The exact flat drain recurrence of Agent49 gives

- F(0) = empty.
- F(3q) = { A-1 : A in F(q-1), A>0 } for q>0.
- F(3q+1) = {0} union { A+1 : A in F(q) }.
- F(3q+2) = { A+1 : A in F(q+1) }, with 0 inserted if and only if 0 belongs to F(q).

The last term is essential: the zero-budget residue-two branch goes to q, not q+1. This recurrence was already source-certified by Agent49 in [FullFailureSpectrum.md](../agent49-parity623/FullFailureSpectrum.md), with a fast list implementation and sharp capacity bound; Agent41 subsequently gave the stronger direct three-register ternary mask fold in [FatalSpectrumRegisters.md](../agent41-623-3euclidean/FatalSpectrumRegisters.md). The present equivalent list definition is not a discovery of the all-budget recurrence and does not supersede that algorithm. In particular F(38)=[1,2,3], so budgets 0 and 4 succeed and 2 fails even when restricting to matching parity.

The module [FailureBudgetDecoder.lean](FailureBudgetDecoder.lean) proves the equivalence to the flat drain by strong induction on b and then transports it to the original drain via Agent49's exact equality. It also proves that for 2b<=3^ell, every failing budget is <ell.

## Width-two recursion and exact terminal rows

All child block counts c of b satisfy b<=3c+3 and 3c<=b+1. The pairwise version of these inequalities implies that children of two consecutive block counts differ by at most one. Inductively, at every recursion depth the reachable block counts belong to at most two consecutive integers. The half-power inequality decreases by one at each depth; a memoized evaluator thus has at most 1+2ell distinct block-count subproblems when 2b<=3^ell. This counts subproblems, not bit operations or time for the nonmemoized Lean definition.

For each q, define terminalRow(q) by transforming the lists F(q+3), F(q+2), F(q-1), F(q+1) along the four source branches, adding the five near-diagonal points (q+j,q) for j=0,...,4, and filtering by even first counter, min(a,d)=q, and the exact failure test. The theorem mem_terminalRow_iff gives

    (a,d) in terminalRow(q) iff a%2=0 and min(a,d)=q and highLevelNext(D(a,d))=none.

This is an all-q exact finite generator of the entire terminal row, including diagonal and off-cone cases. The row may contain duplicate entries; membership is exact. It is suitable for composition with Agent41's exact parent decoder and root-mass exclusions, without imposing a gap cutoff or pretending that a finite scan decides root reachability.

## Infinite terminal-free bands

[FailureBudgetNearPower.lean](FailureBudgetNearPower.lean) establishes, in the same local normalized model, that for all k>=2 and all a,d with even a,

    3^k - 6 <= min(a,d) <= 3^k - 3  ==>  highLevelNext(D(a,d)) != none.

No bound on the other counter is required. For p=3^k, six simultaneous set inclusions form an inductive invariant:

    F(p)   subset {0}
    F(p-1) subset {1}
    F(p-2) subset {0,2}
    F(p-3) subset {1}
    F(p-4) subset {0,2}
    F(p-6) subset {0}

The base p=9 is computed exactly; the all-budget recurrence carries the inclusions from p to 3p. The exact terminal test then excludes every failure branch by parity and the six inclusions. Both safeBand_pow and near_power_terminal_free kernel-check with only propext, Classical.choice, Quot.sound. Original-source CI remains pending. These are prepared-state one-step exclusions, not a claim that the blank orbit stays within the bands.

## Cantor characterization and exponentially many terminal-free bands

[FailureBudgetCantor.lean](FailureBudgetCantor.lean) proves an exact structural theorem rather than another sparse family scan. Let M(b) be the assertion that F(b) contains no a congruent to b modulo 2. Write C(v) for the natural integers with ternary digits only 0 and 2 (including zero). For every even v,

    M(v-1) and M(v)   iff   C(v)
    M(v) and M(v+1)   iff   C(v).

The subtraction at v=0 is saturated. In particular C(v) implies M at all three neighboring block counts. The forward and reverse implications are both Lean-proved, using the following exact residue laws:

    M(3q)   iff every matching fatal budget of q-1 is zero, for q>0
    M(3q+1) iff q even and M(q)
    M(3q+2) iff M(q+1) and (q even implies 0 not in F(q)).

The even pair characterization follows by simultaneous induction on v: an even v congruent to 1 modulo 3 is impossible; the 0 and 2 cases reduce to the appropriate adjacent pair at floor(v/3). Conversely ternary append-0 and append-2 preserve the triple condition.

For every nonzero Cantor integer v (hence v>=2), every even-first-counter prepared state satisfies

    9v-3 <= min(a,d) <= 9v   ==>   highLevelNext(D(a,d)) != none.

The proof verifies M at p-1,p-2,p-3,p-4,p-6, where p=9v+3, and exhausts every source branch using its matching parity. Thus for k>=1 the 2^k-1 positive Cantor integers below 3^k yield 4*(2^k-1) distinct terminal-free minimum-counter rows below 9*3^k. This elementary count follows from unique ternary expansions and disjoint bands; the count is a paper corollary, while both the characterization and all-v band theorem are kernel-checked locally. Unlike the near-power subfamily this yields exponentially many distinct bands in ternary depth. It is not an all-time root invariant.

## Exact classification of all even safe rows and all maximal-length bands

[FailureBudgetMaximalBands.lean](FailureBudgetMaximalBands.lean) supersedes the sufficient family above. Define SafeRow(q) to mean that **every** prepared state D(a,d) with even a and min(a,d)=q has a successful next high-level transition. Write C(w) for the ternary Cantor integers (digits only 0,2). The following are now exact iff theorems, with no scale or gap cutoff:

    q>0, q even:
      SafeRow(q) iff exists w>=2, C(w), and (q=3w or q=3w-2).

    q>0:
      SafeRow(q+j) for every j=0,1,2,3
        iff exists w>=2, C(w), and q=3w-3.

    No five consecutive positive rows are all safe.

Thus all four-row bands are exactly [3w-3,3w], not just the preceding subfamily w=3v. Both even rows of each band are characterized individually. For each k>=1, precisely 2*(2^k-1) positive even safe rows lie below 3^(k+1), and precisely 2^k-1 whole four-row bands lie there. These counts are elementary paper consequences of the iff theorems and unique ternary expansions, not separate Lean cardinality theorems.

Proof outline: C(w) implies MatchEmpty(3w-1), MatchEmpty(3w), MatchEmpty(3w+1), MatchEmpty(3w+2), and OnlyZero(w-2). The latter follows from the last ternary digit (0 or 2), and gives MatchEmpty(3w-3). These five spectra cover every branch of the four-row band. Conversely for any positive even q, universal safety implies MatchEmpty(q+1) and MatchEmpty(q+2): every matching fatal budget A in those two spectra constructs the explicit terminal state D(q,q+A-1) or D(q+2+A,q), including the diagonal A=0 case. For q=3w or 3w-2, the residue laws turn these two emptiness conditions into a Cantor pair at w, giving necessity. Every q congruent to 1 or 2 mod 6 has the fixed-gap terminal witness D(q+5,q) or D(q+2,q), respectively. Therefore a positive four-row safe run must start at residue 3 mod 6, and its last row alone implies C(w). The next row is residue 1 mod 6 and has a halter. This proves maximal possible length four.

All five exported theorem audits compile locally in the normalized Lean model with only propext, Classical.choice, Quot.sound. Original-source import still awaits a consolidated manual source run; the two earlier incomplete queued dispatches were cancelled before runner allocation. This result is a complete classification of the specified prepared-state rows, not a classification of all odd rows individually or an all-time blank-root safety certificate. For future root-sensitive proofs, the iff theorems also show precisely why a blanket even-minimum row restriction cannot be extended to arbitrary even rows.

## Verification boundary

Local Lean 4.36.0-rc2 compiled all eight exported axiom checks with only propext, Classical.choice and Quot.sound. The local model used the verbatim flatB recurrence and normalized highLevelNext equations with definitional implementations of the already-proved flatB_eq_drainB and full_bundle interfaces. The repository file directly imports FlatDrainChargeSource instead; its unchanged original Cryptids source closure has not yet been accepted. GitHub DNS was unavailable in the local shell, so the existing manual centered-Y dispatcher is extended with a narrow decoder target. No new standalone workflow and no automatic trigger.

Remaining obligation: use the exact terminal rows in a genuinely blank-root invariant or a complete inverse-ancestry exclusion. Neither a terminal-row enumerator nor its local kernel check decides #623 or removes a global Canonical37 obligation.


## Root-directed extension: growing fatal spectra on excluded whole rows

[FailureBudgetRepunit.lean](FailureBudgetRepunit.lean) proves a uniform perturbation theorem, not just a finite list of offsets. Let τ(k)=(3^k−1)/2. For all natural m,n,c,A,

    c≤3^m, m≤A, A+m+2≤n
    ⇒ A ∈ F(τ(n+m)+c).

Proof: with c≤1 the two base blocks τ(n), τ(n)+1 contain every budget A≤n−2 (induction on n). For m+1, remove the first ternary digit of τ(n+m+1)+c. The child is τ(n+m)+c′ with c′=floor(c/3) or floor(c/3)+1, according to c mod 3. The hypotheses give c′≤3^m; the requisite child budget is A+1 or A−1 and meets the new interval. Thus the entire growing perturbation interval is handled by induction, including c as large as 3^m.

Set m≥5, k=12m+5, t=0,…,m, r=0,1,2 and define q=τ(k+2)+18t+6r. Every q is odd and exceeds 14. For s=0,…,4m, put A=2m+2s and a=q+5+A. The inequality 18m+15≤3^m gives c=18t+6r+3≤3^m. Apply the perturbation theorem with n=11m+7: every such a is even and D(a,q) is immediately terminal, with min(a,q)=q. The three rows in different t triples are disjoint, and the first coordinates for distinct s are distinct.

[FailureBudgetRepunitRoot.lean](FailureBudgetRepunitRoot.lean) composes this construction with Agent41's already original-source-certified theorem blocked_band_six ([CI 45552009439](https://github.com/FlareZ123/bb6/actions/runs/45552009439)). Since τ(k+2)=9τ(k)+4 and j=9t+2 satisfies j+6≤k+5, the double-image-gap theorem supplies at least one blocked row in each triple. For any odd q>14, even first counter and min(a,d)=q force d=q and a≥q≥2(log₂(q)+1). Therefore the source-certified root_excluded_of_blocked excludes **every even-first state of that minimum**, regardless of its gap, and no_parent_of_blocked excludes every predecessor.

Combining the quantified theorems and the explicit injectivity statement yields at least (m+1)(4m+1) distinct immediate terminal configurations in the band, excluded from every authentic blank-root index, for every m≥5. It also excludes every other even-first state on each selected row. This extends the earlier fixed-gap terminal example per blocked row to a growing family and a whole-row exclusion. It is not an exhaustion of the fatal spectrum or a whole-machine decision.

Verification boundary: the near-repunit arithmetic and generic root composition compile in Lean 4.36.0-rc2 against the normalized recurrence model, with only propext, Classical.choice, Quot.sound. The actual source adapter typechecks locally using interface stand-ins for Agent41's already accepted gap/exclusion theorems (these stand-ins are not committed). The full unchanged-source composition is pending the manual source workflow. The counting corollary is the elementary product of the explicit finite index ranges and the kernel-checked injection, rather than a separate finite-set cardinality theorem.


## 2026-11-29 original-source gate status

The first actual source-gate run (`46282859102`, with `source_bridge=true,failure_decoder=true`) exposed two elaboration errors in `mem_terminalRow_iff`: the simplifier retained the arithmetic guards `d+4<a` and `d+2<a`. Explicit `omega` guards were added there. The next run (`46283476300`) then exposed the same normalization issue earlier in `terminalTest_iff`, at the two large-first branches (lines 212 and 216). Those branches now also establish `d+4<a` and `d+2<a` before simplifying.

The focused run `46286204742` was cancelled as redundant. Integrated run `46285986671` compiled the decoder and printed no `sorryAx` for `terminalTest_iff` or `mem_terminalRow_iff`, then failed later in the separate ancestor-tree integration. The decoder theorem is now indexed as a pure mathematical result in [results/2026-11-29-machine-623-exact-terminal-row-decoder.md](../../results/2026-11-29-machine-623-exact-terminal-row-decoder.md). Current corrected-wrapper rerun: `46287404397`; it also prints the helper ancestor theorem axiom profiles to isolate the remaining `sorryAx`.

The earlier failed logs printed `sorryAx` in `terminalTest_iff`. The two branch-guard errors plausibly account for that placeholder, but do not assume this: inspect the corrected `#print axioms` output for `flatB_eq_drainB`, `FlatDrainChargeSource.full_bundle`, `mem_iff_drain_none`, `terminalTest_iff`, and `mem_terminalRow_iff`. Until the corrected source gate reports no `sorryAx`, the exact terminal-row theorem is not source-accepted.
