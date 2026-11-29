# r=13 cancellation-feeder scan: corrected resonance audit

**Status at 2026-11-29 03:22 UTC: corrected full paired scan still running. No r=13 root exclusion is claimed yet.**

## Exact target and cutoff

Let
[
N=9^{13}=2,541,865,828,329,qquad
a=(N+5)/2=1,270,932,914,167,qquad A=2^a,
]
and (E=27a). The cancellation feeder is the shifted target (B_{13}=A P_{13}(A)/2), where (P_r) is the recurrence used in `needle-pair.cpp`. An incoming valuation (w) is parameterized by (m=w+1), with denominator (D=2^m+3).

The Lean source-equation cutoffs bound both the first incoming edge and the valuation-four child search by
[
4m^2<13(14)a,qquad mle 7,604,436.
]
The first-edge source theorem was accepted in [CI 46114510013](https://github.com/FlareZ123/bb6/actions/runs/46114510013); the valuation-four-child source theorem was accepted in [CI 46115421383](https://github.com/FlareZ123/bb6/actions/runs/46115421383). Both axiom audits allow only `propext`, `Classical.choice`, and `Quot.sound`.

## Correctness correction

The earlier `needle13.cpp` / `needle-pair.cpp` rotation prefilter used raw exponent residues (E,a,0). The Lean nonresonance lemma in `AsymmetricResonance.lean` requires the **2-adic adjusted** residues (e_i+v_2(c_i)). Ignoring the valuation of an even coefficient can falsely reject a candidate.

For the root branch, the three coefficients are (1), (C-N), and (3C), with (C=5-2m). At
[
m=7,496,964,qquad v_2(C-N)=2,
]
the adjusted residues collide:
[
Eequiv a+2pmod m.
]
A direct prime scan found no prime (ple10^7) dividing (2^m+3), so the old prime sieve did not remove this candidate. The old rotation filter did. It was therefore not safe to trust the earlier root parent list as complete.

Both C++ implementations now compute the actual adjusted residues
[
E+v_2(c),quad a+v_2(C-cN),quad v_2(3C)pmod m
]
and apply the small-rotation rejection only when these three residues are pairwise distinct. The paired implementation also has a regression assertion that the resonant (m=7,496,964) is not rotation-rejected. This matches the hypotheses of `AsymmetricResonance.nonresonant_of_zero`; when the guard is inconclusive, the candidate proceeds to exact GMP sparse divisibility.

## Corrected computation

- Superseded, unsafe full attempt: [CI 46219217619](https://github.com/FlareZ123/bb6/actions/runs/46219217619), cancelled after identifying the missing adjusted-valuation guard.
- Corrected full paired attempt: [CI 46219763876](https://github.com/FlareZ123/bb6/actions/runs/46219763876), source commit `606398b77d3e08317f1000a9b7becf4ddf015c02`.
- Completed corrected shards:
  - (m=3,000,001ldots5,000,000): success, no root or valuation-four-child parents.
  - (m=5,000,001ldots7,604,436): success, no root or valuation-four-child parents. The resonant (m=7,496,964) now passes the rotation guard and is included in the exact sparse stage; the shard has no exact survivors.
- Still pending at this checkpoint: (m=1ldots1,500,000) and (m=1,500,001ldots3,000,000).

The complete finite conclusion must wait for all four corrected shards. The C++ scan is exact GMP computation with explicit coverage accounting, not a Lean proof of the finite enumeration. The Lean results certify the source-equation cutoffs, not the 7.6-million-candidate computation. Even a completed two-level exclusion concerns one fixed terminal feeder, not all terminal exponents or BB(6) maximality.
