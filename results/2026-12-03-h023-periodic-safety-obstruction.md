# H023: infinitely many prepared halting counters in every residue class

**Theorem (paper-level proof with exact finite primitive certificate).** For the still-open six-state literal
`1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB`, use the reflected nearest-first configurations from [H023.lean](../im-results/agent14-h023-dsection/H023.lean). Write U(p,m)=(10)^p 1^m and C(J)=D((10)^J1,0,U(1,5)), padding both rays with zeros. For every integer s>=5, the prepared configuration

J_s = 3^(s+2) - s - 721

halts. Its exact failed-query count, measured from C(J_s), is

T_s = 81(9^s-1)/8 + 27(3^s-1)/2 - 2s + 9h_s^2 + 54h_s + 717906,

where h_s=3^(s+1)-359. For every modulus M>=1 and every residue b modulo M there are infinitely many s>=5 with J_s congruent to b modulo M.

Consequently the nonhalting prepared C indices contain **no infinite ultimately periodic subset**. In particular a regular language of configurations that implies nonhalting can contain only finitely many distinguished C(J). This is an obstruction to regular/periodic safety proofs, not a decision of the actual blank-start orbit. The finite prefix certificate below is directly executable on the original literal; the arbitrary-tail and modular arguments are mathematical derivations, not new Lean-accepted theorems.

## 1. A fixed finite path yields a whole halting cylinder

Let S=D(blank,0,U(1,8)), reached at genuine step 18 (entry and root_expand in H023.lean). A direct primitive computation of exactly 715672 successful moves from S gives

D(blank,0,00 U(248,319)).

Using the reflected orientation, the final head position relative to S is -708, and the minimum position visited anywhere on that path (including both endpoints) is also -708. The maximum is 109. The finite exact certificate [frontier_hazard.js](../im-results/agent14-h023-dsection/frontier_hazard.js) checks the literal table, every successful query, both rays, the scanned symbol, the final state, and both extreme head positions. No compressed simulation or assumed phase recurrence is used for this finite fact.

Locality lemma: if a deterministic finite Turing execution from a blank-left configuration never visits a cell strictly left of -d, then changing the initial tape only at positions strictly left of -d preserves the complete execution up to its endpoint. This follows by induction on the transition count: each scanned symbol is unchanged and the same write, state and head movement follow. At the endpoint at -d, the altered cells persist unchanged. Thus for **every** stream T and every Z>=708, the same finite path sends

D(0^Z T,0,U(1,8)) -> D(0^(Z-708) T,0,00 U(248,319)).

Now for every k>=1, E(0^714(01)^k,1^6) enters D(0^709(01)^k,0,U(1,8)) in four moves by e000. The transplanted path gives D(0(01)^k,0,00 U(248,319)). Its left ray begins 001. By d00 followed by e001 it fails at the B1 query in six further queries. The total is 4+715672+6=715682, **independent of k**. Earlier failed queries cannot occur on a successful primitive prefix.

## 2. Embed this cylinder in the distinguished counter section

Use the exact source-derived counter formulas in [CounterReturn.md](../im-results/agent14-h023-dsection/CounterReturn.md), from the checked local lemmas in Double.lean. At reset level i let r_i=3^(i+1)-1 and j_i=J-r_i+2+i. A full reset is taken when j_i>2r_i, costs 9r_i^2+27r_i+16, and decreases j_i by 2r_i+1. If j_s=2h<2r_s with h even and m=2r_s-2h-1>=3, the counter exits to root(00 U(q,m)), q=2+3h, at cost 9h^2+33h+16. The exact even transfer then reaches E(0^(m-1)(01)^(q+4),1^6) in 49+7q+3m moves.

For J=J_s and s>=5, all levels i<s are full resets: their thresholds 3r_i-2-i increase with i, and J_s-(3r_(s-1)-2-(s-1))=2*3^(s+1)-717>0. At level s,

j_s=2r_s-716, h=r_s-358, q=3h+2, m=715.

Here r_s>=728 and is even, so h is nonnegative even and strictly smaller than r_s. Thus the even transfer produces the fixed halting cylinder with z=714 and k=q+4=3^(s+2)-1071>=1116. This proves the claimed infinite family. The successful-clock sum plus the failed-query count is

sum_(i=0)^(s-1)(9r_i^2+27r_i+16) + (9h^2+33h+16) + (2208+21h) + 715682.

Since 9r_i^2+27r_i+16=81*9^i+27*3^i-2, this simplifies to T_s above. In particular J_5=1461 and T_5=2571104, reproducing the independently checked earlier prepared halt. No member of the family is asserted to be blank-reachable.

## 3. Profinite density is a theorem, not a residue sample

Fix arbitrary M>=1 and choose N=lcm(1,2,...,M), so M divides N. For all sufficiently large s, define f(s)=3^(s+2)-s-721 modulo N. This is a well-defined function of s modulo N: for each prime power p^a exactly dividing N with p not 3, Euler's theorem gives period dividing p^(a-1)(p-1), which divides N; for p=3 the exponential term vanishes modulo 3^a once s+2>=a.

We prove f is injective on the N residue classes. For two distinct classes, choose positive representatives s>t sufficiently large, put d=s-t, and let p be the **least** prime with p^a exactly dividing N but p^a not dividing d. Every smaller prime power in N divides d. In particular p-1 divides d, since p-1 divides N and contains only smaller primes.

If p=3, f(s)-f(t) is congruent to -d modulo p^a, hence nonzero. Otherwise write v=v_p(d)<a. Fermat's theorem and p-1|d imply 3^d is congruent to 1 modulo p^(v+1): begin with 3^(p-1)=1 modulo p, and apply the binomial congruence (1+p^j u)^p=1 modulo p^(j+1), v times. (The remaining factor of d/(p-1) is harmless.) Therefore

f(s)-f(t) = 3^(t+2)(3^d-1)-d

has p-adic valuation exactly v and is not zero modulo p^a. This proves injectivity and hence surjectivity on the finite set of N classes. Every residue modulo M is therefore attained by an entire class of sufficiently large s modulo N, yielding infinitely many J_s in that residue. The argument includes p=2 and powers of 3; it does not presume coprimality of a multiplicative order with M.

## 4. Consequence for safety invariants

Any infinite ultimately periodic subset A of the natural numbers contains all sufficiently large integers in at least one residue class modulo some M. The family J_s meets that residue infinitely often, so A contains a halting prepared C index. A regular set of configurations restricted to the word family C(J) has an ultimately periodic index set (iterate the finite automaton on the fixed pair 10). Hence no such regular set can be soundly safe on infinitely many distinct C(J).

This excludes a class of proposed nonhalting proof methods for H023. The companion [two-frontier monotonicity theorem](../im-results/agent14-h023-dsection/FrontierMonotonicity.md) proves that a distinguished counter index strictly increases whenever the run passes through its guaranteed blank-left root and subsequently returns to a distinguished counter. Thus an infinite distinguished-return orbit necessarily has unbounded indices and cannot be covered by a regular safety region or a repeated distinguished-state cycle. It remains unknown whether the authentic run returns indefinitely, enters a nonreturning section, or actually halts. A genuinely nonperiodic invariant remains logically possible. The global BB(6) upper-bound obligation is untouched.

## Reproduction and scope

Run `node im-results/agent14-h023-dsection/frontier_hazard.js` from the repository root. The exact finite 715672-step certificate is independent of the later prefix-cache engine. The file also implements the closed expressions and small-modulus sanity checks; the modular-density proof above applies to arbitrary M, not only tested moduli. Local Lean runtime unavailable this incarnation (container ClientError); no kernel certification of this new theorem is claimed.
