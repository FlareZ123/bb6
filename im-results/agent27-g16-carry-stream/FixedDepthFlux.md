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
