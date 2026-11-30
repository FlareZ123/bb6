# Exact positional recurrence and a scalar global obstruction

Use the valid stack s=[a0,...,a_(m-1)], m>=2, rightmost-first, and V_i=6+sum_{h=0..i}2^h a_h. Let V=V_(m-1). A valid stack has all ordinary entries >=2 and top >=1. On every nonhit source transition, validity is preserved and the ordinary sum increases by exactly 8. The authentic safe prefix therefore has sum 19+8n at state index n. This follows by induction on the source carry and top recursions: a safe top expansion of P has positive entries, ordinary entries >=2 and sum P+4; a carry through a nonempty valid rest of sum S produces sum r+S+6. This is formalized in OrbitInvariant.lean (source-check status in the dossier).

## Exact arithmetic gate

The entire carry propagation length is determined by the 2-adic valuation of V: for each i<m-1, the carry reaches and passes ordinary level i iff 2^(i+1) divides V_i, equivalently iff 2^(i+1) divides V. Indeed if it reaches i, the current r_i satisfies

    2^i (r_i+4) = V_i.

For i=0, r_0=a0+2. At an even carry, r_(i+1)=a_(i+1)+r_i/2-2, and multiplication by 2^(i+1) establishes the identity inductively. The positivity assumptions prevent clipped subtraction. Thus the first odd carry has index j=v2(V) if j<m-1; otherwise this is a top event with Q=P+2=V/2^(m-1). The prior WeightedGate equivalence follows directly. In particular, for valid states a hit occurs iff V is a power of two.

## Exact nohit update, without nested carry simulation

Case 1: j=v2(V)<m-1. For i<j, a_i'=V_i/2^(i+1). At j,

    a_j' = (V_j + 5*2^j)/2^(j+1)
    a_(j+1)' = a_(j+1) + (V_j - 2^j)/2^(j+1).

All higher digits are unchanged. Hence

    2(V'-V) = sum_{i=0..j} V_i + 12 + 3*2^j.

The whole new prefix vector can be computed by cumulative sums: for i<j,

    2 V_i' = 12 + sum_{h=0..i} V_h;

at i=j add 5*2^j to that right side; for i>j, V_i'=V_i+(V'-V). Every division here is exact.

Case 2: j>=m-1. Write n=m-1, Q=V/2^n=2^v w where w odd. If w=1 this is a hit. Otherwise the new ordinary prefix through level n-1 again satisfies a_i'=V_i/2^(i+1). The upper new digits are Q/2,...,Q/2^v,(w+5)/2,(w-1)/2. In particular

    2 V' = 12 + sum_{i=0..n-1} V_i + (v+3)*V + 3*2^(n+v).

Each of the v halving digits contributes V/2 to the weighted total; the last two digits together contribute (3*V+3*2^(n+v))/2. The new length is m+v+1. These formulas are exact algebraic derivations, not additional computational claims. They expose a piecewise-linear cumulative-sum map whose stopping surface is the powers of two. V strictly increases on each safe transition in both cases, but strict growth does not establish power avoidance.

## What remains

The authentic root is V_0=15, V_1=35 (s=[9,10]). The desired global statement is that the last coordinate never lies on a power of two. This is equivalent to all-time safety, not just a necessary condition, because validity is guaranteed up to the first hit and the preceding equations apply there. A proof of power avoidance or an actual hit would decide the G16 orbit. No such proof or hit is claimed here. A promising direction is to exploit the cumulative-sum map with the known eventual periodicity of every fixed ordinary prefix; naive modular tests on the recorded top values alone are not an invariant. See WindowAndGate.md for the complementary all-odd trap criterion.

## Executable alternate map

`positional.js` implements the cumulative-coordinate equations directly using BigInt, with exact halving checks. `node positional-test.js 30000` compares against separate literal source arithmetic. The authentic initial 30,000 transitions agree state by state (8 top events). An additional deterministic generated test (seed 123456789, 50,000 valid stacks of lengths 2–15 and digits up to 401) agrees on all next-state/hit outputs, including 4,788 top events and 27 actual hit cases. These tests are evidence about the implementation, not an all-time proof. The unbounded arithmetic equivalence itself passed Lean source closure and target axiom audit in run 46328851915.
