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
