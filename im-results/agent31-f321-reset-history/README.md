# F321 mixed-quotient positive-word steering

## Target statement

For every odd positive modulus (m), every (k\ge 0), and (M=2^k m), a positive word in the two source moves
[
H(x,v)=(x+1,2v),\qquad F(x,v)=(x+6,4v-3x+6)
]
acts on the mixed quotient (x\bmod M, v\bmod m) as
[
(x,v)\longmapsto(x,v+6).
]

The intended Lean statement is `positive_vertical_shift` in [ModularSteering.lean](ModularSteering.lean). The file is an intermediate research artifact; do not promote it to `results/` until its complete import closure and axiom audit pass CI.

## Positive-word construction

Finite pigeonhole on (1,2,2^2,\ldots,2^m\pmod m), followed by cancellation of the initial power using (gcd(2,m)=1), gives (r>0) with (2^r\equiv1\pmod m). Put
[
L=Mr,\qquad N=Mm,qquad u=2^{r-1}\pmod m.
]
Then (H^{L-1}) represents the inverse of (H) on the mixed quotient.

Use the following quotient maps:
[
G(x,v)=(x+4,v-3x+12),\
G^{-1}(x,v)=(x-4,v+3x-24),\
T(x,v)=(x,v-3x+30),\
T^{-2}(x,v)=(x,v+6x-60).
]
The first is represented by (F H^{-2}). The conjugated commutator (H G H^{-1}G^{-1}) is (T), and (H T H^{-1}T^{-2}) is the vertical shift by six.

Replace all inverse operations by positive powers:
- (H^{-1}) by (H^{L-1});
- (G^{-1}) by (G^{N-1}), since (G^{N-1}\equiv G^{-1}) on the mixed quotient;
- (T^{-2}) by (T^{2m-2}).

In chronological list order, the word is
[
W_H=H^{L-1},\
W_G=W_H W_H F,\
W_{G^{-1}}=W_G^{N-1},\
W_T=W_{G^{-1}}W_H W_G H,\
W_{T^{-2}}=W_T^{2m-2},\
W_U=W_{T^{-2}}W_H W_T H.
]
The quotient action of (W_U) is ((x,v)\mapsto(x,v+6)).

## Proof dependencies and status

- `odd_power_period` formalizes the finite pigeonhole/cancellation step.
- `ZCong` and `Cong` encode quotient equality by explicit integer quotient witnesses.
- `runPair_preserves` proves every source word preserves the mixed congruence.
- The iterate formulas for (H,G,T) justify the positive replacement powers.
- `positive_vertical_shift` composes the word certificates.

This is only the modular group-word slice. It does not yet solve the terminal residue-selection step or establish a complete BB(6) upper bound.


## Current community routing (29 November 2026)

The exact F321 literal
`1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`
is present as representative **88/515** in the current community roster. Its expanded equivalence group has two literals; the sibling is
`1RB0RD_1RC1RF_1LD---_1LE1RA_0LF0LB_0LA0RC`.
This group is not among the nine pending community decisions. The source-counter theorems in this directory concern the F321 representative only; do not transfer a halting decision or primitive-time bound to the sibling without a source-proved transport. The representative remains a live holdout target under the 29 November routing snapshot.
