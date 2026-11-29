# r=13 cancellation-feeder root exclusion

**Status: complete corrected four-shard scan; the fixed r=13 cancellation feeder is excluded from the blank-start orbit.**

## Exact target and source-derived cutoff

Let
- $N=9^{13}=2,541,865,828,329$,
- $a=(N+5)/2=1,270,932,914,167$,
- $A=2^a$,
- $E=27a$.

The cancellation feeder is the shifted target $B_{13}=A P_{13}(A)/2$, with $P_r$ given by the recurrence in `needle-pair.cpp`. An incoming valuation $w$ is parameterized by $m=w+1$, with $D=2^m+3$.

The Lean source-equation cutoffs bound both the first incoming edge and the valuation-four parent's incoming edges by
[
4m^2<13(14)a,qquad 1le mle 7,604,436.
]
The first-edge source theorem passed [CI 46114510013](https://github.com/FlareZ123/bb6/actions/runs/46114510013); the valuation-four-child source theorem passed [CI 46115421383](https://github.com/FlareZ123/bb6/actions/runs/46115421383). Both axiom audits allow only `propext`, `Classical.choice`, and `Quot.sound`.

## Corrected exact computation

The corrected paired GMP enumerator in `needle-pair.cpp` scanned all four disjoint intervals for both targets. Coverage counts sum exactly to 7,604,436 in each branch.

| $m$ interval | Root parents | Valuation-four parent's parents |
|---|---:|---:|
| 1–1,500,000 | $w=4$ only | none |
| 1,500,001–3,000,000 | none | none |
| 3,000,001–5,000,000 | none | none |
| 5,000,001–7,604,436 | none | none |

Aggregate root coverage: sieve 6,794,190; rotation 20,512; sparse exact rejections 789,733; exact divisibility survivors 1. The sole parent is $m=5$, hence $w=4$.

Aggregate valuation-four-child coverage: prime sieve 3,520,785; 5/7-adic lifts 3,259,045; rotation 20,873; sparse exact rejections 803,733; exact divisibility survivors 0. No parent exists at any admissible valuation.

The complete run is [CI 46219763876](https://github.com/FlareZ123/bb6/actions/runs/46219763876), using source commit `606398b77d3e08317f1000a9b7becf4ddf015c02`. Each segment asserts exact accounting of every candidate.

## Resonance correction and regression

An earlier rotation filter used raw exponent residues $E,a,0$ rather than the 2-adic adjusted residues $e_i+v_2(c_i)$ required by `AsymmetricResonance.nonresonant_of_zero`. This could falsely reject the root candidate $m=7,496,964$, where $v_2(C-N)=2$ and $Eequiv a+2pmod m$. No prime $ple10^7$ divides $2^m+3$, so the old prime sieve did not remove it.

Both `needle-pair.cpp` and legacy `needle13.cpp` now require pairwise-distinct adjusted residues before applying the small-rotation rejection. The paired implementation has a regression assertion for this $m$. In the corrected scan this candidate moved from the rotation count into the exact sparse stage and failed exact divisibility; it is not a parent.

## Reverse-tree conclusion

The sole immediate predecessor of $B_{13}$ has valuation $w=4$ and shifted counter
[
B_1=(16A P_{13}(A)-80)/35>3.
]
The complete second-level scan finds no predecessor of $B_1$. Since the shifted blank root is $3$, $B_1$ is not the root and cannot be reached from it; therefore neither $B_1$ nor $B_{13}$ is blank-start reachable.

This is a fixed-feeder, two-level reverse-tree exclusion. The finite enumeration is exact GMP computation with explicit coverage, not a Lean proof of all 7.6 million individual outcomes. The Lean theorems certify the source-equation cutoffs, not the finite scan itself.

## Stronger terminal-exponent follow-up

The terminal exponent associated with this feeder is
[
K_{13}=13(9^{13}+5)-1=33,044,255,768,341.
]

For this exponent, $K_{13}+1=26a$ and $A=2^a$. The unique large cancellation valuation is $m=a$, with $C=5-2a=-9^{13}=-3^{26}$. Hence

$
2^{K_{13}+1}+5-2a=A^{26}-3^{26}=(A+3)P_{13}(A),
$

so its exact parent is $B_{13}=A P_{13}(A)/2$. The terminal scan checks that no other ordinary immediate parents exist.
The original-source gate for the all-depth affine inverse theorem passed as [CI 46220498664](https://github.com/FlareZ123/bb6/actions/runs/46220498664). The first terminal scan attempt [46220523542](https://github.com/FlareZ123/bb6/actions/runs/46220523542) was cancelled because it used an extra 8/5-based cutoff not included in the cited Lean theorem. `terminal-sparse-scan.cpp` now uses only the kernel-checked ordinary bound $m < H+2\lfloor n/m\rfloor+2$; its 8/5 rotation remains only a sufficient rejection inside the scanned range. The corrected complete scan, including the unique large cancellation exception, is running as [CI 46220906661](https://github.com/FlareZ123/bb6/actions/runs/46220906661).

Even if the terminal scan finds only this cancellation feeder, the conclusion would exclude this one terminal exponent, not all terminal powers or BB(6) maximality.
