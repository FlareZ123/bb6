# Quantitative fatal residue cylinders for Antihydra

## Claim and scope

Work in the already-established shifted arithmetic model: one round maps
`(x,b)` to `(x+floor(x/2), b+2)` for even x and to
`(x+floor(x/2), b-1)` for odd x. The arithmetic iteration is total; reaching
credit -1 is the stopping event. The actual Antihydra seed is (8,0).

For any a,r,u in N with u odd, put M=2^r u. For every n>0 there exists x in

    [a+M 2^n, a+2 M 2^n)

with x=a (mod M), such that for **every** integer credit b satisfying
0<=b and b+2r<n, the arithmetic orbit from (x,b) reaches credit -1
within r+n rounds. The same x works for all these credits.

This is an exact obstruction to residue-saturated low-credit safety sets,
including some non-Presburger candidates. It is not a decision about the
specific seed (8,0), and does not reduce the global Canonical37 cover count.

## Proof

Write F(x)=x+floor(x/2). A shift of 2^r d preserves all first r parity
choices and changes F^r(x) by exactly 3^r d. This follows by induction,
using the fact that the first shift is even and its image shift is
3*2^(r-1)d. In particular the credit change over these r rounds is
unchanged. Also, F^n(1+2^n m)=1+3^n m, with n consecutive odd rounds.

Let A=F^r(a), c=3^r u. The multiplier c is odd, so there is a unique
residue d in [0,2^n) with A+cd=1 (mod 2^n). Choose
x=a+M(d+2^n). It has the required congruence and size, and
F^r(x)=A+c(d+2^n)=1 (mod 2^n). Thus the next n rounds lose n credits.
The first r rounds can gain at most 2r credits. The final total credit
is at most b+2r-n<0. Since the only downward increment is -1,
nonnegative initial credit forces an earlier or equal crossing of -1.

The Lean proof constructs d by choosing successive low bits, with no
external search. The dyadic interval, congruence, universal credit
quantifier, and time bound are all in the theorem statement.

## Consequence for candidate invariants

Let S be any set of arithmetic states all of whose future rounds avoid
credit -1. It cannot contain, for every sufficiently large x in a
fixed arithmetic progression, a state (x,b_x) satisfying

    0 <= b_x <= c log2(x) + C,  c < 1,

for fixed real constants c,C. Indeed x in the constructed intervals has
log2(x)=n+O(1), so b_x+2r<n for all sufficiently large n. This
contradicts the theorem. The formal theorem `no_low_credit_fill` gives
the exact integer dyadic-interval version of this consequence; the
real-log asymptotic inference above is a paper corollary.

The restriction concerns **filling** a residue class with low-credit
states. It does not rule out sparse, seed-specific invariants, invariants
with additional independent coordinates that prevent filling, or
arbitrary non-Presburger invariants. In particular it does not refute
the seed-specific width conjecture. It gives a necessary limitation on
any attempt to prove that conjecture using a finite congruence
abstraction together with a subunit logarithmic credit barrier.

Compare the previously documented Palomar no-semilinear-invariant theorem:
the present statement makes no semilinearity assumption on S, but it
requires the explicit low-credit saturation hypothesis above.

## Reproduction

```sh
lean im-results/agent14-antihydra/ResidueBarriers.lean
```

Locally checked with Lean 4.36.0-rc2, commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a.
Axiom audits of `run_shift`, `odd_multiplier_residue`,
`fatal_progression` and `no_low_credit_fill` list only propext,
Quot.sound and (for the latter two) Classical.choice. No sorry,
external axioms, finite enumeration, or empirical extrapolation.
This file formalizes the arithmetic model independently; it is not a
new proof of the already-established machine-to-arithmetic reduction.
