# Independent-counter Raw44 sweep candidates (594, 601, 647)

**Status:** exact symbolic transfer discovery succeeded for all nine machine/case pairs. The generalized normalization and conditional invariant closure theorems compile in original Lean 4.36.0-rc2, but the full machine-specific transfer proofs and entry proofs have not yet been accepted. Do not register these three leaves until they are.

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

1. Run python discover_variable_sweeps.py (all 3 IDs by default). It reproduces the nine exact symbolic operation streams, with 60 distinct B-empty returns each.
2. Run python generate_variable_sweep_lean.py in the same directory. This produces Raw44Multi<ID>.lean with concrete primitive and sweep lemmas and three proposed positive-cost Path lemmas. Compile with the original repository dependencies and Agent16VariableSweep.lean. The generator is intentionally untrusted, and its full output has not been accepted.
3. Agent16VariableSweep.lean defines the variable-labelled words and proves that normalization is sound for *arbitrary* environments. Agent16CounterInvariant.lean proves nonhalting conditional on the three exact transfer lemmas plus one blank entry; both compile locally using original Lean dependencies. The latter uses offset n,k,r, hence initial values (26,2,10,2).
4. If direct generated modules are too slow, shard declarations by case and by 20–30 operation blocks; compose using join0. The entry traces can also be split at known B-return stages. Convert the three Path lemmas to the offset F/G interfaces using rep append and literal normalization, then apply Agent16CounterInvariant.never.
5. Register only the final NeverHalts theorem for every compatible completion in the scanner registry. No global count claim.

This is a genuinely different invariant from the regular-language and single-parameter sweep certificates: a decreasing inner counter is reset from an independently growing outer counter.
