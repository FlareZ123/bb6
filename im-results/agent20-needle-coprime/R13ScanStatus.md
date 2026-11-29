# Complete fixed terminal exclusion at r=13

**Status:** the authentic Space Needle terminal exponent **K = 33,044,255,768,341 is excluded from blank-start reachability** by a complete exact three-level inverse tree, using source-certified arithmetic cutoffs and explicit finite GMP checks. The finite scan is not itself Lean-certified. This does not settle any other terminal exponent.

## Exact targets and complete reverse tree

Use shifted counter b=d+2, blank b=3, terminal b=2^K. Set N=9^13=2,541,865,828,329, a=(N+5)/2=1,270,932,914,167, A=2^a, K=26a-1. Let P=(A^26-N)/(A+3), which is an integer by the geometric factorization.

An incoming valuation w is parameterized by m=w+1, with D=2^m+3. The all-depth affine representation and source inverse equation are described in [TerminalAffine.md](TerminalAffine.md). The complete reverse tree is

```
2^K
  └─ m=a: B=A P/2
       └─ m=5: B1=(16 A P-80)/35
            └─ no parents
```

All three nodes are strictly greater than the shifted blank value 3. Since any nonroot reachable node has an immediate predecessor, the leaf B1 is unreachable; hence B and the terminal power are unreachable too.

## Complete terminal parent scan

The root affine form is n=K+1, L=1, d=0. The original-source all-depth affine adapter passed [CI 46220498664](https://github.com/FlareZ123/bb6/actions/runs/46220498664). Its two-term rotation dichotomy limits ordinary m to m < H+2 floor(n/m)+2, using H=46 from bitlength(2K+5). Beyond this range, any legal m≥4 must satisfy exact signed-power cancellation. The uniqueness theorem gives at most one such m. Here m=a is that cancellation because n=26a and 5-2a=-9^13.

The corrected [terminal-sparse-scan.cpp](terminal-sparse-scan.cpp) enumerated every ordinary index 1–8,129,507 and tested the unique large exception separately. [CI 46220906661](https://github.com/FlareZ123/bb6/actions/runs/46220906661) succeeded at source commit `398ddb5147bea1656591f74a81820f270be49d7c`. The [downloaded artifact 15294488580](https://github.com/FlareZ123/bb6/actions/runs/46220906661/artifacts/15294488580) contains:

```
EXCEPTION_PARENT m=1270932914167 w=1270932914166
K=33044255768341 n=33044255768342 Lbits=1 dbits=0 blank=0 ordinary=8129507 exception=1270932914167 exceptionChecked=1 exceptionParent=1 range=1..8129507 prime=7243299 lifted=0 rotation=93656 sparse=792552 exact=0 complete=1 parents_m=1270932914167, seconds=1563.28
```

The ordinary counts sum to exactly 8,129,507 and no ordinary parent survives. The sole exceptional parent is exactly B, since (A^26-3^26)/(A+3)=P.

## Complete exceptional-feeder inverse tree

The Lean source-equation cutoffs for both B and B1 give 4m²<13·14·a, hence 1≤m≤7,604,436, accepted in [CI 46114510013](https://github.com/FlareZ123/bb6/actions/runs/46114510013) and [CI 46115421383](https://github.com/FlareZ123/bb6/actions/runs/46115421383) respectively. The source adapter and cutoffs have only standard Lean axioms.

[CI 46219763876](https://github.com/FlareZ123/bb6/actions/runs/46219763876) at source commit `606398b77d3e08317f1000a9b7becf4ddf015c02` completely enumerated the four disjoint intervals for both targets using `needle-pair.cpp`:

| m interval | B parent | B1 parent |
|---|---|---|
| 1–1,500,000 | m=5 only | none |
| 1,500,001–3,000,000 | none | none |
| 3,000,001–5,000,000 | none | none |
| 5,000,001–7,604,436 | none | none |

B coverage: 6,794,190 prime sieve; 20,512 rotation; 789,733 sparse exact rejections; 1 exact survivor. B1 coverage: 3,520,785 prime sieve; 3,259,045 5/7-adic lifts; 20,873 rotation; 803,733 sparse exact rejections; zero exact survivors. Both sums equal 7,604,436. The m=5 edge gives B1=(16AP-80)/35, as above.

## Soundness corrections (historical)

The earlier feeder scan had incorrectly used raw exponent residues E,a,0 instead of adjusted residues e_i+v₂(c_i). At m=7,496,964, v₂(C−N)=2 and E≡a+2 mod m, so a raw-residue rejection was unsound. Corrected `needle-pair.cpp` and `needle13.cpp` require distinct adjusted residues and regress this index; it reached exact sparse divisibility in the corrected run and was rejected.

The earlier terminal scan [46220523542](https://github.com/FlareZ123/bb6/actions/runs/46220523542) was cancelled because its global 8/5 cutoff did not yet have a matching kernel proof. The accepted finite scan uses only the prior conservative cutoff; its per-index rotation filter remains a sufficient rejection. The new standalone [TerminalRationalCutoff.lean](TerminalRationalCutoff.lean) independently proves a stronger all-depth 8/5 cutoff; it is not needed for this fixed exclusion and has not yet been imported by the original-source CI gate.

## Remaining quantifier

The complete tree rules out this one authentic terminal exponent K, including its unique very large feeder and every ordinary alternative. The overall halting criterion still existentially quantifies over all K≥2. No whole-machine or BB(6) upper-bound verdict follows.
