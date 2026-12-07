# F119: two-tag ternary acceleration and terminal exponent restriction

Machine: `1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB` (upstream #417 / suspect_15). This is a live member of the historical 608 holdout roster.

## 2026-12-07 source-accepted fast sixth gate

The exact CRT/linear-lift inverse refinement in [F119LinearLift.lean](F119LinearLift.lean) and [F119FastInverse.lean](F119FastInverse.lean) is source-accepted ([CI 47902049504](https://github.com/FlareZ123/bb6/actions/runs/47902049504), commit `1ff5c72ad3b68054eeb2d28494e14f6cf78ebb1f`). Credit Agent32's prior CRT binomial-lift identity and exploratory arithmetic; the new part is the kernel-checked linear solver, its connection to the exact machine inverse theorem and the scalable executable refinement. The concrete sixth inverse gate in [F119FastSixth.lean](F119FastSixth.lean) has also passed original-source CI ([47903904853](https://github.com/FlareZ123/bb6/actions/runs/47903904853), commit `bbf1609101cedbe54144c41c3051093e26af3dab`): every actual terminal exponent satisfies at least one of its 380 generated affine families. Its residue-union density is 12855494/688800000, about 1.8664% (independent arithmetic count, not a halting verdict).

[fast_inverse.py](fast_inverse.py) agrees with the older exact lists through depth six; depths 7–10 yield 1900, 10025, 55878, 327759 families respectively. Cumulative full-period work through depth ten would test 128429164 periods versus 8127020 coarse tests, about 15.8× fewer tests. These deeper counts are computational exploration, not accepted deeper root gates. [F119LiftUniversal.lean](F119LiftUniversal.lean) and [F119FastInvariant.lean](F119FastInvariant.lean) (commit `88b9bc885d6ac41a5d3352c7fb7ee4dcd608281d`) locally elaborate the extended-Euclid and period-readiness argument; they require separate exact-source auditing before relying on them. The current 1094/515 roster still contains the exact F119 literal; the six-gate reduction is not a resolved machine, parent decrement, or determination of BB(6).

## Established theorem

For the copied upstream three-counter recurrence, blank-root halting is equivalent to reaching a section `(3^k,1)` with `k mod 12 = 0 or 3`. The immediately preceding section, whenever such a power is reached from a nonterminal root path, must have tag 1 and ternary valuation 1; its first coordinate is (9·3^k−33)/10 when k mod 4 = 3 and (9·3^k−39)/10 when k mod 4 = 0.

The first gate eliminates all other terminal exponent classes; the second gate below restricts them further to 0, 3, 39, 48 modulo 60 and is original-source accepted. None of these four classes has yet been proved unreachable. The new [modular obstruction](ModularObstruction.md) proves that every fixed-modulus generic tag-1 graph is strongly connected, excluding ultimately periodic section safety invariants (paper proof with a locally kernel-checked arithmetic core). The actual root decision remains open.

## Reduction

A section (x,c) denotes D(0,x−1,c), x≥4, c∈{1,2}; the initial section is (4,1). Factor x=3^h m with 3∤m. The following returns are exact:

* m=3t+1, t≥1: (x+c+h+t+2,1).
* m=3t+2: (x+c+h+t+3,1).
* m=1: let r=(c+x−1+h) mod 3. If r=0 the recurrence halts; otherwise the return is (x+c+h+4−2r,r).

Every nonterminal return increases x strictly. In the root-compatible section invariant, tag 2 occurs only at x=3^a+a+1, a≥2. Such a section and its generic successor lie strictly between consecutive powers. Power-to-power returns are also impossible.

For a generic tag-1 predecessor of 3^k, put p=3^h and M=3p+1. Powers of three modulo M are among ±3^j, 0≤j≤h. For h≥2 the necessary residue is p+h+3 or 2p+h+4, both excluded by the gaps between these signed powers. For h=0 the output is even. For h=1 the residue calculation modulo 10 gives the two formulas above. The halt test imposes k mod 3=0.

## Evidence and reproduction

`F119.lean` is a pure Std proof, checked locally with Lean 4.36.0-rc2. Run `lean F119.lean`. Main declarations: `F119.root_halts_iff`, `F119.incoming_power`, `F119.root_halts_iff_restricted_power`. The printed axiom sets are subsets of propext, Classical.choice and Quot.sound; no sorry or native_decide.

The proof currently uses a literal transcription of the arithmetic transition from Google DeepMind cryptids, Apache-2.0, commit 3647718b5df22e1a61462dec0376bd204526285a, [original module](https://github.com/google-deepmind/cryptids/blob/3647718b5df22e1a61462dec0376bd204526285a/BusyBeaver/BB6/M_1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_HHH1LB.lean). That module supplies the raw-machine acceleration theorem. The import-connected equivalence including the stronger second gate subsequently passed pinned original-source CI 45547394921; see source status below.

## Next obligation

Decide reachability from (4,1) of the two remaining power classes. A useful inverse formulation for tag-1 generic sources is y=(3p+1)t+pr+h+3+δ, where r∈{1,2}, p=3^h, δ=1 exactly for r=2. The inverse is finite for a given target, but a uniform proof over unbounded exponents needs stronger arithmetic structure.


## Second inverse gate (25 November 2026)

The restricted terminal powers have at most four remaining exponent classes modulo 60:
`k ≡ 0, 3, 39, 48 (mod 60)`. This eliminates six of the ten classes allowed by the first inverse gate. It does not assert that any remaining power is reachable.

For k ≥ 4, every first-parent target has the form 10y+C=3^(k+2), with C=39 when k≡0 (mod 12), C=33 when k≡3 (mod 12). Its predecessor cannot be a tag-2 exception or a pure-power return. Indeed 2·3^(k−1)<y<3^k; either exceptional source arises from 3^a with a≤k−1 and gives y≤(4·3^a+7a+18)/3 <2·3^(k−1). The root (4,1) is also outside this window.

For a generic tag-1 predecessor x=3^h(3t+r), r∈{1,2}, the target equation is

    3^(k+2) = 10[(3·3^h+1)t + 3^h r + h+3 + [r=2]] + C.

All h≥6 are impossible: set p=3^h, M=3p+1. Powers of 3 modulo M lie in the signed list ±3^j for 0≤j≤h. Since 2(39+10(h+4))<p, the required residue for r=1 is strictly between p and 2p+1, and for r=2 strictly between 2p+1 and 3p+1−p/3. Neither interval contains a signed power. For h<6 a full 120-exponent period modulo 10M suffices. A kernel-decided enumeration leaves exactly h=1, and the following necessary possibilities:

| k mod 60 | C | r | Second predecessor x |
| ---: | ---: | ---: | --- |
| 0 | 39 | 1 | (3^(k+4)−681)/100 |
| 3 | 33 | 2 | (3^(k+4)−687)/100 |
| 39 | 33 | 1 | (3^(k+4)−627)/100 |
| 48 | 39 | 2 | (3^(k+4)−741)/100 |

For k<4 the residue restriction follows directly from the earlier mod-12 restriction. Thus the exact local root-halting equivalence can restrict k to these four classes.

**Proof status:** [F119Inverse2.lean](F119Inverse2.lean) compiled with Lean 4.36.0-rc2, using only propext, Classical.choice and Quot.sound. [F119RootInverse2.lean](F119RootInverse2.lean) compiled locally against temporary exact-signature interfaces of the prior local recurrence; original dependency compilation is required before claiming full kernel closure. [F119SourceBridge.lean](F119SourceBridge.lean) transports every branch to the pinned original Cryptids acceleration and composes the four-class root equivalence. Its branch map and local stopping/iteration conversion were locally checked on literal definition mirrors; the original source import subsequently passed the manual audit described below. No mock interfaces are committed.

The next mathematical target is actual exclusion or attainment of the remaining four power families, preferably a root invariant or an unbounded inverse-tree argument rather than repeated finite-depth enumeration. The exact BB(6) champion bound remains unchanged.


## Uniform affine inverse theorem

This generalizes the two special inverse gates to arbitrary affine exponential targets. Write a target as (y,1) with D*y+C=3^N, D>0, 3∤D, C≥0. Let H,A≥2 satisfy

    2(C+D(H+4)) < 3^H,
    B(D,C,A) = (A+1)(D(6A+17)+3C) < 3^A.

Both inequalities persist at every larger index (proved by induction). Such H,A always exist because an exponential dominates a polynomial. If additionally

    3^N > D(2·3^A+3A+7)+C,

then **every root-invariant predecessor is generic tag 1 with h<H**, and conversely every legal such generic branch is an actual edge. See `F119AffineRoot.edge_iff_branch`. Thus symbolic expansion of each exponential-affine family is finite: for h=0,...,H−1 and r=1,2 check divisibility and positivity in the equation

    3^N = D(3·3^h+1)t + C + D(3^h r + H_r),
    H_r = h+3+[r=2].

The congruence is periodic in N modulo the multiplicative order of 3 modulo D(3·3^h+1), since this modulus is coprime to 3. Once a legal t is obtained, the exact predecessor has

    D' = D(3·3^h+1)
    C' = 3^h(3C+D(3H_r−r))
    N' = N+h+1
    D'x+C' = 3^N'.

The generic exclusion reduces D*r modulo 3 to 3q+u (u=1,2). Its target residue mod M=3·3^h+1 is u·3^h+E−q, E=C+D H_r, with 1<E−q<3^h/2. It lies strictly between consecutive signed-power residues. The pure-power exception yields 3^N=3^a D + (D(a+3)+C), impossible for 0<remainder<3^a. For the tag-2 exception x=3^a+a+1, exact factorization implies 3^h divides a+1, hence 3^h≤a+1. Multiplying the target by 3^(h+1) yields 3^(N+h+1)=3^a D(3·3^h+1)+E', where 0<E'≤B(D,C,a). For a≥A it is impossible by the same remainder argument. All a<A produce y≤2·3^A+3A+7, hence cannot meet the stated large-N bound. For N below the cutoff, check the finitely many exact low-exponent targets directly.

**Status:** All arithmetic lemmas in [F119AffineInverse.lean](F119AffineInverse.lean) compile locally with Lean 4.36.0-rc2 and ordinary kernel axioms only. [F119AffineRoot.lean](F119AffineRoot.lean) compiles against the temporary exact-signature F119 interface and actual affine arithmetic module; its only nonstandard axiom is the interface theorem invariant_power_tag, whose actual implementation is in F119.lean. Do not interpret the interface test as a complete source audit. This establishes a reusable finite branching theorem, not a proof that the infinite ancestry tree misses the blank root.

## 2026-11-25 source-audit checkpoint

Pinned original-source CI [45547394921](https://github.com/FlareZ123/bb6/actions/runs/45547394921) succeeded at 04:35:56Z. Its exact inputs were original F119 upstream module at 3647718b5df22e1a61462dec0376bd204526285a, F119.lean, F119Inverse2.lean, F119RootInverse2.lean, and F119SourceBridge.lean. The theorem `F119SourceBridge.raw_halts_iff_second_classes` depends only on propext, Classical.choice, Quot.sound. No whole-root decision follows merely from the four exponent classes. The generalized affine theorem is queued for the same exact source closure.

## Third inverse gate (7 December 2026)

The four second-parent families have D=100, N=k+4 and C=681,687,627,741 respectively. The general affine inverse theorem now excludes every non-generic predecessor for k≥12 (A=11), and every generic valuation h≥8. The only reachable small-section values below 32 are 4,8,14,22 with tag 1, so k=0,3 are impossible. The eight finite modular periods for h=0..7 are 60,300,60,120,60,300,420,240. The exact branch table is:

| Previous k class (mod 60) | Third-parent h,r | Necessary k class |
|---|---|---|
| 0 | 0,2 | k≡0 mod 60 |
| 3 | 1,1 or 1,2 | k≡183 or 243 mod 300 |
| 39 | 0,2 | k≡39 mod 60 |
| 48 | 1,1 or 1,2 | k≡108 or 228 mod 300 |

Thus only 14 of the previous 20 allowed residues modulo 300 remain. The finite arithmetic table in [F119ThirdArithmetic.lean](F119ThirdArithmetic.lean) compiled locally with Lean 4.36.0-rc2 using ordinary kernel `decide`; [F119ThirdRoot.lean](F119ThirdRoot.lean) locally elaborated against exact-signature temporary interfaces (not committed). The actual-source bridge [F119ThirdSourceBridge.lean](F119ThirdSourceBridge.lean) must pass the pinned original-source audit before source acceptance. No decision of F119 follows solely from this restriction. 

The third gate's exact original-source audit [47893776886](https://github.com/FlareZ123/bb6/actions/runs/47893776886) succeeded at source commit ac09ad5e5515a598d08ee3db094b1f4183846302, including the actual general affine inverse modules and raw bridge. 

## Reusable inverse-tree certificate and fifth gate

[F119InverseTree.lean](F119InverseTree.lean) replaces a hand-written proof per inverse layer by an executable, kernel-checked relative-period expansion. Each family (D,C,s,a,L) requires k≡a mod L and D*x+C=3^(k+s) at an actual reachable section. For h below the checked high-valuation cutoff, use a relative period q with 3^(L*q)≡1 modulo D*(3*3^h+1). Only j in 0..q-1 must be tested for k≡a+L*j mod L*q. A fuel-bounded binary modular exponentiation has a general correctness theorem; it does not construct exponentially large powers during enumeration. The relative period candidate bound uses lcm and gcd, but its correctness is not assumed: every concrete period is checked explicitly in Ready. Exceptional source cutoffs are also checked explicitly. The theorem child_exists and its iteration depth_realized preserve an actual reachable predecessor, not merely a congruence.

The first generations have 4,6,17,80 families (two through five inverse steps). Kernel decide proves all Ready obligations through the fifth gate and the 80-family count. root_fifth_family returns an actual reachable ancestor satisfying one of these 80 affine families; root_halts_iff_fifth_classes is the corresponding halting equivalence. Independent Python enumeration gives 20,426 admitted residues of 840,000 (about 2.43%) versus 56,000 of 840,000 (6.67%) at the second gate. The residue count is computational evidence; the Lean theorem concerns exact family membership. It is not a decision of the remaining terminal families. Local elaboration used exact-signature temporary interfaces for the already source-audited predecessors; the new theorem requires its own actual-source audit.

### Further inverse layer and exact periodic union count

The fifth-gate source audit [47895432936](https://github.com/FlareZ123/bb6/actions/runs/47895432936) succeeded. [inverse_tree_enumeration.py](inverse_tree_enumeration.py) independently enumerates the families and computes their exact union by CRT prime-power factors, grouping equal surviving class subsets. It removes classes contained in others; hence fifth-gate density is 2918/120000 (equivalently 20426/840000). Sixth-gate computational enumeration yields 380 affine families and 12855494/688800000 surviving residues (1.8664%). This latter density and the sixth gate are not asserted as source-audited results. The script can emit a sixth-gate Lean proof candidate via `--lean F119Sixth.lean`. Monolithic readiness checking exceeded 3GB and was stopped; the generated candidate splits the 17 child-list equalities and 80 individual Ready obligations, with a final exact list-membership proof. The generator is research tooling; only successful kernel and authentic source checks establish the theorem.
