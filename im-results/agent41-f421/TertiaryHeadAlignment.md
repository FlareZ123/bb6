# Dyadic alignment of the normalized tertiary head

**Status:** kernel-checked structural lemma; not yet a source-level proof of the F421 next-secondary guard.

## Result

TertiaryHeadAlignment.lean proves that the normalized head recurrence preserves the predicate

\[
\operatorname{aligned}_i(u::us)
\;:\Longleftrightarrow\;
2^{\max(i-1,0)}\mid u
\quad\land\quad
\operatorname{aligned}_{i+1}(us).
\]

The first two positions are intentionally unconstrained. The exponent is natural-number subtraction i-1, so the first two divisors are 1.

The recurrence in TertiaryHead.lean is:

1. drain twice, each time starting with accumulator 2;
2. boost the second survivor list by 1,2,4,...;
3. append the terminal ghost 2^len + A + B.

The proof is stronger than checking only the surviving cells. drainAligned tracks both the survivor index and the terminal accumulator. A deletion adds an input divisible by the current positional power; a survivor doubles the accumulator and advances the survivor index. Thus the output remains aligned and the terminal accumulator is divisible by the next positional power. stepAligned then shows that the two accumulators and the ghost are aligned as well. iterateStepAligned lifts this to any finite number of normalized head steps.

The file prints axiom dependencies for the four principal theorems. On Lean 4.36.0-rc2, the only reported axioms are Lean's standard propext and Quot.sound; there is no sorryAx.

## Secondary-P consequence

If a normalized head value u at position i encodes the corresponding Q-run as q = 8*u - 1, and the crossing cap at positional scale B=2^i is 2*B-1, then the resulting P-run is

\[
p=q-(2B-1)=8u-2^{i+1}.
\]

secondaryP_dvd proves that 2^(i+1) divides p whenever 2^(i-1) divides u. If p>0, secondaryP_pos_multiple gives the positive-multiple form required by the divisibility branch of sPGood.

This is the useful structural feature: the normalized head's birth rule is not arbitrary. Its positional boost and terminal ghost preserve enough 2-adic alignment to make the associated secondary P-run divisible at its own scale.

Positivity is also internal to the normalized recurrence. positiveHeadFrom is preserved by both drains, the boost, and the positive terminal ghost. secondaryP_positive shows that alignment plus a positive normalized head value forces the crossed P-run to be positive. Consequently iterateHeadPositiveMultiple proves, for every finite n from the actual initial head [5], that the entire secondaryPList has the positive-multiple form at every positional scale. No separate numerical P-positivity assumption is needed for this normalized suffix.


The list-level theorem alignedSecondaryP packages the arithmetic for an entire normalized head list: if alignedFrom i us, then every entry in secondaryPList i us is divisible by its own positional 2^(j+1). The first two head positions need no alignment hypothesis beyond divisibility by 1, because the factor 8 in q=8*u-1 already supplies the required factors 2 and 4. From position 2 onward, the drain/boost invariant supplies the additional powers. Thus, under the source projection described below, the whole normalized suffix—not merely a finite computed prefix—falls into the divisibility branch of sPGood. Positivity remains a separate obligation, to be supplied by the source P-lower bounds.

The theorem alignedSecondaryP_positiveMultiple_of_headPositive makes the reduction match the exact positive-multiple shape, and iterateHeadPositiveMultiple instantiates it from [5] for every finite number of normalized steps. This isolates the remaining work to the source projection and the three fixed cells; no additional arithmetic, positivity estimate, or per-birth case analysis is needed for the normalized suffix once that projection is established.

## What remains to connect

The source-level recurrence is already related to F421PrimaryEvents by F421PrimaryEventsBridge.tNext_eventStep and tIter_eventIter. The Python analysis in PrimaryEvents.md uses the corresponding head_of / head_step projection. The missing proof is to formalize that exact projection in Lean, including the three fixed cells and the terminal ghost, and then identify the resulting P-runs with the cells in the sPrimary list. Until that bridge is kernel-checked, this result is a conditional structural reduction, not a proof that blankNextSecondarySeed satisfies sPrimary.

The next high-value task is not another event-prefix replay: prove the one-step projection from the F421PrimaryEvents event state to TertiaryHead.step, iterate it through tIter, and use the alignment theorem to discharge the unbounded near-head birth suffix. The first-three-cell obligations and the exact source sPGood orientation must be handled explicitly in that bridge.
