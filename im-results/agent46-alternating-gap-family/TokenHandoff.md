# Complete counted B0 handoff and arbitrary one-run seams

The remaining 1LC cut in OpaqueHandoff.md is now fully resolved as a one-return transport, including suffixes beginning 0 or 1. This is an exact canonical-map theorem, not a decision for an authentic blank-root orbit.

## Decoder prefix lemma

For a 1LC scanner prefix returning to A with ordinary separator D=1, let T be its emitted right-run tokens (excluding the initial far token 1), and C its scan cost. Let P_i(T) be the forward pair decoder on T with initial pending i=0 (even start) or i=1 (odd start); it produces gap word O, cost K, and pending b. The two b values have complementary zero/nonzero status. For a continuation U, compute its ordinary section S(U). If it halts, the prefix also halts with cost C+c(U). Otherwise select i with b=0 iff S(U) is even. For an even child remove its initial 20. For an odd child with b>1 replace its first gap a by 2 0^(b-2) (a-2), adding 9(b-1) to decoder cost. This follows directly from pair(b,c)=(2,0^(b-2),c) costing c+9b-4, versus pair(1,c)=(c+2) costing c+5; the same difference holds for a final pending-token finish. Then prepend O and initial 20 iff i=0. Total cost adds C+K plus 12 times (outer-even indicator minus child-even indicator), and the pending replacement surcharge if applicable. Gate multisets add. Leading 3^n emits 2n ones and adds 4n scan cost and 6n decoder cost, preserving pending. No bounded-run assumption occurs.

## Complete B0

For input 3^n 123 U, write U=1^j g W, with g absent at EOF. The prefix emits [1,1,2], with the B0 continuation as follows (run exponents denote token counts):

- If g=0, consume it and inspect h. For j=0 the combined token sequence is [1,1,2,3]; otherwise [1,1,2,2,1^(j-1),2]. Total scan cost 4n+4j+15. If h=0 consume it and apply the prefix lemma to the remaining suffix. Otherwise finish with a=1, residual gap h-1 if present, and untouched farther suffix.
- Otherwise the combined tokens are [1,1,2,2,1^(j+1)]. Total scan cost 4n+4j+14. If g=2 consume it and apply the lemma to W. Otherwise finish with a=1, residual g-3 if present, and W.
- In both cases the two prefix F0 gates are at 2 and 3. In a terminal finish, select the unique nonzero pending and apply the ordinary final-token equation; charge 18 for even start or 6 for odd start.

These cases exhaust all natural gap words and EOF. They use the actual Bscan equations in section-1LC.js; no suffix is silently replaced by EOF.

## Common unbounded one-run seams

For all nine variants, input 3^n 2 1^j 2 3^y U (n,j,y>=0) returns to A,D=1, with tokens 1^(j+3+2y) beyond the initial far token and scan cost 4(n+j+y)+8. Input 3^n 2 1^j 00 3^y U (y>=1) has tokens 1^(j+1),2,1^(2y) and scan cost 4(n+j+y)+9. Both emit only ordinary tokens; the positive 3-run in the second case restores the child pending to 0 or 1. Hence the same prefix lemma without replacement applies even to the two defect decoders. In the first family, parity is preserved iff j is odd; in the second iff j is even. These generalize 212,2112,200 and allow arbitrary simultaneous large runs. All generated prefix lengths and costs are exact BigInt; no expansion of a one-run is needed.

## Evidence and scope

Run node test-token-handoff.js: 2,800 B0 cases and 14,400 all-nine common-seam cases, 17,200 total (8,403 even, 8,595 odd, 202 halts). Counts include runs above 10^21. Independent exact section implementations match endpoints, counted cost and all F0 gates. These are diagnostics supporting the algebra, not the proof by sampling. The earlier opaque-handoff entry now delegates its 123 branch to this total handoff.

The original root-invariance quantifier, multi-collision domain coverage and actual machine decisions remain open. No original-source Lean acceptance is claimed.
