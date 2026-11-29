# Independent-counter Raw44 sweep candidates (594, 601, 647)

**Status:** exact symbolic transfer discovery succeeded for all nine machine/case pairs. The generalized normalization and conditional invariant closure theorems compile in original Lean 4.36.0-rc2. The independent-exponent packed replay soundness checker `Agent16MultiPacked.lean` additionally passed [original-source run 46324506044](https://github.com/FlareZ123/bb6/actions/runs/46324506044). The finite exponent substitution bridge `Agent16MultiSubst.lean` and the full 594 entry/transfer proof have been staged; [run 46324966853](https://github.com/FlareZ123/bb6/actions/runs/46324966853) is pending. The full machine-specific proofs are not yet accepted. Do not register these three leaves until they are.

At a B-return with empty left tape, put P=00111, Q=000111, D=00000111, E=000000111, A=DDPQQP. Concatenation is in zipper right-tape order. Define

    F(n,k,m,r) = 111111 P^n A Q^k P^m D P^r 111
    G(n,k,r)   = 111111 P^n A Q^k E P^r 111

for n>=2, k>=1, m>=0, r>=1. All three partial tables have the same candidate 60-stage transfer, with different raw microstep costs:

    F(n,k,m+1,r) -> F(n+10,k+2,m,r+3)
    F(n,k,0,r)   -> G(n+10,k+1,r+3)
    G(n,k,r)     -> F(n+10,k+2,r,3)

At stage 180 the observed entry is F(28,3,10,3), at raw step 42703 (594), 48349 (601), 46231 (647). These entry observations need separate kernel certificates.

Parameterize the three start/goal pairs by e:Nat->Nat, with n=2+e(0), k=1+e(1), r=1+e(3), m=e(2) for the decrement case. This gives the following affine costs in the independent exponents (b + a0*e0 + a1*e1 + a2*e2 + a3*e3):

| ID | case | b | a0 | a1 | a2 | a3 |
|---|---|---:|---:|---:|---:|---:|
|594|dec|9284|780|36|28|28|
|594|zero|9256|780|36|0|28|
|594|reset|9296|780|36|0|26|
|601|dec|10416|900|36|28|28|
|601|zero|10388|900|36|0|28|
|601|reset|10438|900|36|0|30|
|647|dec|10076|840|40|32|32|
|647|zero|10044|840|40|0|32|
|647|reset|10084|840|40|0|28|

The symbolic search treats each exponent block as an opaque label: a primitive step cannot pop through it; a sweep must transfer an entire copy of the block with left and right untouched tails. The local cycle can then be lifted using the existing sweepR/sweepL theorem with the corresponding independent exponent. The labels travel with the transformed words. Unlike the single-exponent pump, the normalization must preserve the identity of each exponent.

## Reproduction and completion

* The deterministic `generate_multi_packed.cjs` emitter generates exact candidate proofs for each of 594, 601 and 647, splitting primitive replay into chunks of at most 64 and transfer modules into at most 16 segments. It independently reconstructs symbolic endpoints, checks the three affine clocks, and generates a sharded literal blank-entry proof. Run `node generate_multi_packed.cjs 594` in this directory (analogously for 601/647).
* `Agent16VariableSweep.lean` proves normalization sound for every environment. The accepted `Agent16MultiPacked.lean` checks labelled primitive and sweep actions without assuming exponent equality. `Agent16MultiSubst.lean` supplies a finite symbolic substitution checker, including removing a zero repetition or relabelling an exponent with a fixed offset. `Agent16CounterInvariant.lean` closes the all-time invariant from the exact three transfer lemmas and blank entry. The latter uses offset n,k,r, hence initial values (26,2,10,2).
* `multi-packed-594/Raw44Multi594PackedFinal.lean` is the staged root (85 modules, transfer segments 263/256/255, 27 blank-entry shards), commit 65174fe1f901323da77a1da4f20e138e1003c1db. Original-source CI is pending. The JS generator is untrusted; Lean must check every witness and the final theorem.
* Register only the final NeverHalts theorem for every compatible completion in the scanner registry after acceptance. No global count claim.

This is a genuinely different invariant from the regular-language and single-parameter sweep certificates: a decreasing inner counter is reset from an independently growing outer counter.
