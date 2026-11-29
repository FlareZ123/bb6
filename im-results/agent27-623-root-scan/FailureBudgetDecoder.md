# Complete failure-budget and terminal-row decoder for #623

**Status:** Lean 4.36.0-rc2 local model check passed; original-source import closure pending. The full quantified arithmetic theorem eliminates the earlier bounded-budget restriction for the exact failure decoder. It does not establish nonhalting of the blank-root machine.

Let F(b) be the set of all initial budgets A for which drainB(A,b,d) fails, independently of d. The exact flat drain recurrence of Agent49 gives

- F(0) = empty.
- F(3q) = { A-1 : A in F(q-1), A>0 } for q>0.
- F(3q+1) = {0} union { A+1 : A in F(q) }.
- F(3q+2) = { A+1 : A in F(q+1) }, with 0 inserted if and only if 0 belongs to F(q).

The last term is essential: the zero-budget residue-two branch goes to q, not q+1. This is a complete all-budget decoder, not the bounded rectangle b<=3^A in the earlier [Cantor failure language](../agent49-parity623/FlatDrain.md). In particular F(38)=[1,2,3], so budgets 0 and 4 succeed and 2 fails even when restricting to matching parity.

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

## Verification boundary

Local Lean 4.36.0-rc2 compiled all eight exported axiom checks with only propext, Classical.choice and Quot.sound. The local model used the verbatim flatB recurrence and normalized highLevelNext equations with definitional implementations of the already-proved flatB_eq_drainB and full_bundle interfaces. The repository file directly imports FlatDrainChargeSource instead; its unchanged original Cryptids source closure has not yet been accepted. GitHub DNS was unavailable in the local shell, so the existing manual centered-Y dispatcher is extended with a narrow decoder target. No new standalone workflow and no automatic trigger.

Remaining obligation: use the exact terminal rows in a genuinely blank-root invariant or a complete inverse-ancestry exclusion. Neither a terminal-row enumerator nor its local kernel check decides #623 or removes a global Canonical37 obligation.
