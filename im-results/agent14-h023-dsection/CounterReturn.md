# H023: scalar counter section and ternary-scale exception gate

**Status:** exact paper-level acceleration using the already kernel-checked local source rules in H023.lean and Double.lean, with independently reproduced primitive computation for a new prepared-state halt. No blank-tape halt or nonhalt verdict, no common-source Cover, and no global roster decrement. The new scalar section is not yet a Lean theorem.

## Counter section

For the exact H023 literal `1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB`, use the reflected nearest-first words and names from [Double.lean](Double.lean). Write U(p,m)=(10)^p 1^m, Z(p,m)=root(00 U(p,m)), and C(j,p,m)=D((10)^j 1,0,U(p,m)), with implicit zero padding. Denote the distinguished counter entry C(J)=C(J,1,5).

The blank seed is root(U(1,1)) at step 3. Source theorem root_expand sends it to root(U(1,8)) in 15 steps; three root_consume rounds give root(U(7,2)) in 84 further steps. The terminal double entry reaches C(6) in 39 more steps, so the genuine scalar starting point is C(6) at ordinary step 141.

Let the current counter after s reset rounds be C(j,1,2r+1). The source theorem counter_step reduces j by 2, increases p by 3, decreases m by 2, and costs 6p+18. After h such rounds its cost is 9h²+15h. If j>=2r, perform r rounds, reaching C(j-2r,1+3r,1). The counter_reset or counter_reset0 theorem costs 12r+16. Therefore:

- if j>2r, the reset gives (j,r) -> (j-2r-1,3r+2), clock 9r²+27r+16;
- if j=2r, the same clock gives root(U(1,6r+5)).

Initially r=2. Thus at reset level s>=0,
r=3^(s+1)-1, j=J-3(3^s-1)+s.
Both expressions follow by summing the exact reset recurrence. Each reset strictly decreases j, so this is a terminating arithmetic reduction for every J>=0.

If j<2r, put h=floor(j/2). The h ordinary rounds leave p=1+3h and odd m=2r-2h+1. The source theorems counter_low0 and counter_low1 give the **exact** boundary and clock:

| j | root output | clock from C(j,1,2r+1) |
| --- | --- | --- |
| 2h | Z(2+3h,2r-2h-1) | 9h²+33h+16 |
| 2h+1 | root(U(4+3h,2r-2h-1)) | 9h²+33h+24 |

There is no possible halt within these successful source-certified segments.

## Safe scalar transitions and exception equation

For any p>=0,m>0, repeated root_consume has clock 6a²+(6p+4)a for a rounds and sends (p,m) to (p+2a,m-2a). For odd m, this ends at U(p+m-1,1), then root_expand and the even drain lead to C(2(p+m-1)+4). For even m, drain to U(p+m-2,2), then terminal_double entry reaches C(p+m-3) when p+m-2>=1 (the degenerate p=0,m=2 returns to U(1,5)). These clocks are implemented in counter_return.js.

For Z(q,m), the checked root_zero and root_consume rules give root((10)^3 110 U(q,m)) in 23 moves. If q odd and m>=3, internal_odd gives root(U(q+6,m-1)), then even drain yields C(q+m+2). The same scalar result holds for q odd,m=1 by double_entry directly. If q even,m=1, internal_even_one gives U(1,2q+16), then the even drain yields C(2q+14).

For q even,m>=3, the source theorem internal_even_reduce gives precisely the E section E(z,k)=E(0^z(01)^k,1^6) at total clock 49+7q+3m from Z, where z=m-1 and k=q+4. No universal safe claim is made for this E branch.

Putting the boundary expressions together yields a scalar transition on J with residual j and r as above:

| final residual | next distinguished state or exception |
| --- | --- |
| j=2r | C(12r+14) |
| j=2h+1<2r | C(8+2h+4r) |
| j=2h<2r, h odd | C(3+h+2r) |
| j=2h<2r, h even | E(2r-2h-2,6+3h) |

Since r is even, h even implies h<=r-2 and z>=2. Consequently every exception reached directly from a distinguished C(J) lies on the exact ternary-scale family

**3z+2k = 2*3^(s+2), z>=2, k>=6, z=2 mod 4, k=0 mod 6.**

The equation follows by substituting the displayed z,k. The previously identified prepared E halts need not belong to this thinner family. A proof of safety for only this family would *not by itself* finish H023: E may return to a Z root and cause an additional exception off this line. The code therefore follows general Good roots rather than assuming every gate re-enters C.

## New genuine obstruction on the ternary-scale family

The conjecture that all direct-C exception gates are safe is **false**. The fixed-buffer cylinder actually gives infinitely many such prepared halters, meeting every modular residue: see [the periodic safety obstruction](../../results/2026-12-03-h023-periodic-safety-obstruction.md). At reset level s=5 with J=1461, r=728, j=740, h=370, the exact source-derived counter clock 1,845,444 reaches Z(1112,715). Its 9,978-move transfer reaches E(714,1116). This gate satisfies 3z+2k=4374=2*3^7, but it halts after 715,682 queries. Thus the prepared C(1461) halts on query **2,571,104** (2,571,103 successful moves).

Independent direct original-table BigInt replay checks both exact intermediate configurations and the final B1 failed query, rather than relying on the accelerator. Run `node counter_return.js hazard`. The paper-level arithmetic and finite exact literal computation are reproducible; the new prepared halt is not yet kernel certified and C(1461) is not known blank-reachable. This is strictly stronger than the earlier unrestricted Good counterexample: even the direct-C ternary-scale exception line contains a halting input.

Exact accelerated finite sweeps over every even h<r at s=0,...,5 return to Good for all 179 cases through s=4; at s=5, 363 of 364 return to Good and the one above halts before any Good return. This is finite evidence, not an all-time safety or classification theorem.

## Authentic orbit and remaining question

The tested arithmetic/explicit-stack runner starts at the proven C(6) and reaches the following successive C indices:

6, 40, 64, 76, 328, 400, 454, 596, 1414, 3612, 5092, 5832, 6202, 16884, 36580.

The four exception gates on this prefix, E(390,144), E(318,252), E(122,546), E(346,6042), return respectively to U(317,86), U(407,50), U(549,157), U(4074,4367), in 172974, 233796, 28457, 11676313 successful moves. These are exact macro computations, not a new source-kernel trace proof. At C(36580), E(22454,25368) is the next exception. The original explicit BigInt runner reaches its 500000-macro budget, but the [guarded edge-run evaluator](EdgeRunAcceleration.md) now returns to U(20950,32068) after 2,475,453,521 successful moves and then C(53015). The new arithmetic engine has no bit-sized tape allocation; `node rle_return.js trace 20` continues this computation.

The [arbitrary-tail and recursive prefix evaluator](PrefixReuse.md) resolves these earlier computational bottlenecks and reaches more than 10^348 authentic successful moves. The missing mathematical problem is now a seed-specific nonperiodic frontier/index invariant or an authentic halt, not another bounded simulation. A uniform safe ternary-scale gate theorem is disproved; seek a seed-specific exclusion of the actual halting gate subset, or an authentic halt. Avoid another bounded bit-level replay as the primary method. The known source-kernel reduction in H023.lean remains valid.
