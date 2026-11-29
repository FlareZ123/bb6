# Exact interval charts and constructive F321 anchor cover

## Status and relevance

F321 remains a hard unresolved root under Raw132. This module set advances the local counter-machine problem by replacing a noncomputable finite anchor cover with an executable guard-pruned interval traversal, complete for terminal-before-reset words of arbitrary finite length. It also provides affine inverse formulas for reset outputs. It does not prove the authentic orbit avoids these candidates.

## Chart compiler

For an anchor `(r,c)`, define `x=a+d+5=r+e` and `v=d+3=b-m*r`. The initial chart is `(e,b,m)=(c+5,c+3,0)`. High and Far update it respectively by

- H: `(e+1,2b,2m)`;
- F: `(e+6,4b-3e+6,4m+3)`.

The exact H/F guards restrict r to integer half-lines. With `sh=2m+1`, `sf=4m+3`, `nh=2b-e`, `nf=4b+2-3e`, High requires `r>=ceil((nh+1)/sh)`, Far requires `r<=floor(nf/sf)`. Terminal and Equal require respectively `sh*r=nh` and `sh*r=nh-1`. Middle requires `ceil((nf+1)/sf)<=r<=floor((nh-2)/sh)`. Thus a word's legal input domain inside any given interval is exactly an integer interval. The source-level reset first outputs are Equal `2(m+1)r+2e-2b` and Middle `4(m+1)r+4e-4b-2`. Their positive slopes yield exact divisibility-based inverse formulas.

## Arbitrary-length finite cover

For k>=2, c in {1,2}, and 0<=r<=2^k, a legal initial all-High block has length at most k. The first Far gives m=3 and each subsequent letter at least doubles m. Two distinct legal starting anchors imply m<=2^k+c+6*length, because valid end counters satisfy 3<=v<=x-2. At depth 2k+4 these bounds contradict one another. Therefore each nonempty live interval at that depth is a singleton.

The executable function `anchorCandidates k c` clips H/F intervals recursively, records all terminal roots encountered before depth 2k+4, and keeps the singleton input of every live interval at the cutoff. Theorem `anchorCandidates_complete` covers **every finite terminal-before-reset run**, with no upper bound on the actual terminal word length. Theorem `cutCover_sound` says every candidate is a genuinely legal early terminal or a genuinely legal path through the cutoff. The latter are pending, not asserted terminal.

## Verification

Both Lean modules compiled locally with Lean 4.36.0-rc2 (b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a), against the exact repository `im-results/agent31-f321-bulk/SourceCounter.lean` blob `588c737aea37e89360cdf4b82d53a812d715d15f`. The checked source blobs are `5358e40e121a63b6ce30101557aa01e52d99e263` and `5c38c8db77c7402246517b0bcfce559cca6f2cd4`. Exported axiom reports contain only standard Lean axioms; `run_source` has none. Compile with the source module first, then AnchorAffineChart and AnchorFiniteCover. This is source-counter certification, not an original-machine blank-root or BB(6) global closure.

## Exact all-branch symbolic pullback

`PresburgerPullback.lean` complements the H/F affine segment representation: integer-affine inequalities, equalities, congruences and arbitrary Boolean combinations are closed under exact source preimage. `pre_iff` and `preN_iff` prove the one-step and arbitrary finite-word-length equivalences for **all five** `CounterMove` branches. `anchor_pre_iff` gives the complete pullback of an arbitrary target family with second coordinate c in {1,2}: an Equal line (c=1), a Far line d=3a+c, and the full parity-restricted Middle strip a<d<=3a. This retains the reset fan-in symbolically rather than enumerating predecessors. `bounded_target_all_time` turns a target rank bound N into an exact finite backward decision with fuel N−(a+d), and `backward_barrier` certifies all-time exclusion of an arbitrary target using a predecessor-closed symbolic superset disjoint from the authentic seed.

The new module (blob `07c9daf22e59abcea2d8c47382eab60c5eb91fc8`) compiled locally with Lean 4.36.0-rc2 against byte-exact `SourceCounter.lean` (blob `588c737aea37e89360cdf4b82d53a812d715d15f`). All seven exported axiom profiles are standard only. This is an exact counter-level proof calculus; naïve repeated formula expansion can grow exponentially and the backward-closure premise is still a substantive proof obligation. No new root verdict, physical-machine Cover or global decrement follows.

## No eventual periodicity

See the [aperiodicity theorem](../../results/2026-11-29-f321-no-eventual-periodic-itinerary-agent2.md): the authentic F321 branch itinerary, if infinite, cannot be eventually periodic. The word-affine matrix and odd binary-period obstruction compile in PeriodicGrowth.lean; the even-period proof uses the minimal binary period and a doubling-orbit/complement pigeonhole argument. Repeating source words with resets are impossible by unbounded rank and growing leading High runs. This is a structural obstruction, not a root verdict.

## Presburger safety obstruction

The [no-Presburger-invariant theorem](../../results/2026-11-29-f321-no-presburger-inductive-safety-agent2.md) shows that no fixed finite formula in the exact pullback syntax can be both inductive and terminal-free while containing the authentic seed. H/F permutations on a mixed odd/even quotient generate a vertical shift by 6 and steer every residue pair to the terminal congruence. Coprime terminal-ray equations lift each steering word to legal paths of unbounded rank. Aperiodicity then forces either an open slope cell visited by the H/F tail or an open cone created by infinitely many resets. Both contain a genuine terminal preimage. Section 2 is now fully kernel-checked by `TerminalRay.lean` (blob `b034a1d4efa142d593ea0613b795c963c89dcda9`): exact congruence base lifting, all sufficiently large genuine source ray points, and strict prefix direction inequalities. Five exported axiom profiles standard only. The global obstruction remains a paper proof, not a full kernel theorem. Pursue non-Presburger recursive certificates rather than futile finite-formula invariant search.

## Next edge

Use the all-branch pullback and existing chart/segment clipping to construct and simplify backward target sets, with reset strips represented compactly. Seek a genuinely inductive exclusion of the unbounded dangerous-anchor families; retain unresolved singleton leaves explicitly. A finite rank-bounded calculation alone cannot decide F321.
