# Fixed-depth flux exclusion (Agent 27, 2026-11-30)

## Theorem

Freeze the causal lower prefix at a birth, leaving the top digit (x\ge1) hypothetical (it is never split, merely accumulates input mass). A lower signal has mass zero for quiet, (a) for add (a), and (c+4) for carry (c). At every carry phase let (Q=x-2+\sum m(e)), summing through the current signal. This equals the actual gate (P+2) if it is the first carry after birth: preceding adds are accumulated in the top and the current carry gives (P=x+\sum a+c). All later hypothetical gates give the same formula as if the top had absorbed the earlier carries as masses, rather than growing. They are not actual gates after that growth.

Write the exact ultimately periodic lower signal driver as (U W^\omega). Let (S=\sum_{e\in W}m(e)>0), (D=2^{v_2(S)}). At each carry phase in (W), its entire infinite sequence of hypothetical gates is (Q_j+nS), (n\ge0), where (Q_j>0) is the first occurrence. If (D\nmid Q_j), then no term with (n\ge1) is a power of two: all terms are greater than (D), while every power at least (D) is divisible by (D). Thus testing the finite prefix and first period for literal powers and each periodic carry phase for nonzero residue mod (D) suffices. The criterion may be strengthened when (S/D) is divisible by 5: a phase divisible by 5 can never be a positive power of 2.

For a genuine causal periodic lower prefix, conservation gives (S=8|W|). Indeed every ordinary transition satisfies (x'+m(e')=x+m(e)) for (x\ge2); sum through the lower prefix and telescope over its exact return period. The original base stream has mass 8 per macro step. The eventual period length has factors 2 and 5 only by the previous modulo-five level-period theorem.

## Exact computational result

Run `node fixed-depth-flux.js 35` from this directory. The receipt `fixed-depth-flux-35.json` records all 35 authentic materialized top depths from 2 to 69. For every one:

- No literal power in the transient carry phases or the first period.
- Every periodic carry phase has **nonzero** residue modulo (D); the optional factor-five criterion is unnecessary in all 35 cases.
- Exact period mass is eight times duration, with positive phase gates.

Consequently, conditional on the exact lower-driver computation, each of these frozen depths has an infinite arithmetic exclusion, not just a long finite scan. At depth 69 the period has 721028 carry phases, duration 184467440737095516160000000, and the minimum circular distance to a multiple of (D=18889465931478580854784) is 6419587656489391.

## What remains

This is **not** a proof for all future depths. In the actual orbit the top splits and a different lower driver is created, so one needs an induction preserving nonzero periodic phase residues under the birth operation or some other all-depth bound. The proof for each frozen depth is conditional on its computed exact ultimately periodic description, not a standalone Lean-certified raw-machine result.

Credit: this uses the existing causal carry-stream mass conservation and earlier G16 flux analysis. The new observation is a single modulus obtained from the period mass that excludes every future hypothetical gate at a fixed depth; the observed strength is nondivisibility by its entire 2-primary factor rather than a test of individual gates.


## All consecutive levels, not only actual top depths

The hook `onLevel` in sparse.js now exposes the lower driver immediately after every ordinary run is installed, including intermediate runs installed by the geometric part of a split. At a birth with gate Q, the entire upper mass immediately after absorbing the incoming carry is Q+2. Subtract the newly installed run at each intermediate level; the remainder is the collapsed hypothetical top digit x. This preserves the same mass-flux interpretation even if that level never was an actual top. The initial depth-one driver has x=19 and constant base carry mass 8. This gives a consecutive level-by-level sequence.

The extended receipt `fixed-depth-flux-69.json` establishes the same exclusion at **every consecutive depth 1 through 69**. The command `node fixed-depth-flux.js 35` now reproduces this stronger receipt. The older 35-top receipt remains for comparison.

At any installed level i, the hypothetical gate at time t (after the incoming signal) has the closed expression 17+8t minus the sum of the first i−1 ordinary digits at time t. This is the same conserved mass calculation from the initial total 19. The residue problem can therefore be studied as a sequence of finite prefix-state transducers; after a level is installed, it no longer depends on its upper levels.

A direct sufficient preservation estimate would require the least positive incoming carry-phase residue modulo the old dyadic period factor to exceed the largest new ordinary value at output carries, since the new cumulative gate equals the incoming one minus that value. This coarse estimate succeeds at only 1 of the first 68 lifts, so it is not the needed induction. An additional correlation between residue and the actual local output digit is needed.

A root-mass-only induction is false: the alternative initial pair [5,14] has the same total mass 19 and identical base driver mass 8. Its first two frozen depths exclude every hypothetical power, but it has a hypothetical power 32 at depth 3 (after the first split), and an actual hit at time 10, depth 5. The pair [14,5] similarly hits at time 2, depth 3 despite depth 2 exclusion. These are not G16's actual root [9,10]; they show why a correct inductive invariant must exploit more than total mass, period factors, and parent phase exclusion.

The new periodic phase test has an adaptive smaller certificate: if m is the maximum valuation v2(Q) over first-period carry phases, then any dyadic divisor 2^a of the period mass with a>m already excludes all later powers. On the 69 observed levels m is at most 23 (depth 67); at depth 69, m=19 while the period mass valuation is 74. This large margin may permit compressed modular proofs instead of expanding a 74-bit modulus or full exact period mass. The margin itself is evidence, not a universal bound.


## Uniform local-state robustness of the periodic phase obstruction

There is a stronger sufficient condition which does not depend on the exact choice of periodic response of the newly installed ordinary digit. Fix the parent period W containing at least one carry, with mass S and D its dyadic factor. For any two ordinary trajectories driven by the same signal, the distance is unchanged under additions/quiet and at a carry is at most (d+5)/2, where d is the old distance. The latter follows by subtracting the exact equations 2x'=x+c+2+5e. In particular, distances <=5 stay <=5, and larger distances strictly shrink at each carry. Two periodic responses synchronized on the same input phases therefore differ by at most 5 at **every** phase: otherwise apply the strict shrinking bound over a common return period, contradicting return to the initial distance. This does not require the two responses to have the same cycle length.

Let q_j denote the parent's hypothetical gate at an incoming carry phase j. Let x'_j be the reference ordinary response immediately after this carry, including odd-branch responses (even if they emit no carry). The collapsed next-level gate is q_j-x'_j. For any other periodic response y', the difference in collapsed gate values is at most 5. Therefore if the circular distance of q_j-x'_j to D Z is greater than 5 at **every incoming carry phase**, no periodic response of that ordinary digit can produce a next-level carry gate divisible by D. The next-level mass over any synchronized return period is a multiple of D by conservation, so all sufficiently large hypothetical powers are excluded. Transient phases and small powers still require their own checks.

This uses the parent D, not the possibly larger child D. It is a universal condition over the possible periodic local state responses, not over changed parent drivers or changed collapsed mass offsets.

`node fixed-depth-window.js 35` gives [fixed-depth-window-68.json](fixed-depth-window-68.json): **66 of the 68 successive lifts**, namely every lift to depth 4 through 69, meet this stronger sufficient condition. For the first two lifts the window test is inconclusive; the exact phase test already excludes them. At the final lift the least distance is 3996941268142190, far above the required 5. This is materially stronger than checking only the actual periodic local state: every periodic response to each of these 66 fixed parent drivers is protected against the high-power residue obstruction, including responses on a different residue-cycle branch. It provides a concrete target for an all-depth argument: prove that the input-dependent five-wide exclusion persists under the actual sequence of transformed parent drivers. The alternative root counterexamples above show that arbitrary initial mass alone cannot give such a theorem.

Formal arithmetic: FixedDepthFlux.lean passed [run 46419766425](https://github.com/FlareZ123/bb6/actions/runs/46419766425). FixedDepthWindow.lean synchronized response contraction passed [run 46420507347](https://github.com/FlareZ123/bb6/actions/runs/46420507347), and its exact window-to-modular-exclusion theorem passed [run 46420698618](https://github.com/FlareZ123/bb6/actions/runs/46420698618). No raw-table transport or global invariant is asserted.


The adaptive robust-response receipt [fixed-depth-window-adaptive.json](fixed-depth-window-adaptive.json) gives a smaller sufficient dyadic modulus for each of the 66 successful lifts. At any carry phase the uncertainty interval has only 11 integers; there can be at most one multiple of 16, which supplies the maximum valuation if present (otherwise valuation <=3). Take one more than the maximum valuation across the intervals, provided none contains zero. For the 66 successful lifts the required exponent is at most 27, and at depth 69 it is only 23, versus the parent's 72. This is an exact compressed criterion and may enable a smaller modular invariant; the finite observed maximum is not a proved uniform bound across all future depths.

The equal-mass counterexample can be seen without a large simulation. For root [5,14], depth one has gates 17+8t (odd and >1). The first digit initially emits A(5), then cycles 8→7→9→10→8, emitting C(5), A(6), A(7), C(6). The depth-two first period carry gates are 26 and 49, with shift 32; neither is a power and both have nonzero residue modulo 32. Nevertheless the exact source arithmetic at state index 9 has top P=30 (Q=32), as checked by `FixedDepthRootCounterexamples.lean`. Hence even an exact certificate of both initial frozen depths plus the true conserved root mass is insufficient for an inductive conclusion.
