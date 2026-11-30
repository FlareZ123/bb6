# G16 inverse geometry and periodic power exclusion

**Status:** exact paper-level theorems for the local G16 arithmetic model, exhaustive finite tests and counterfactual all-repeat exclusions at 35 authentic birth depths. No all-depth root decision, no local raw-machine Cover. See [the pinned source](https://github.com/Yeyito777/bbchallenge-discoveries/blob/8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b/bb6-reductions/g16/rocq/theories/Spec.v) and [main dossier](README.md).

## Exact inverse geometry of every safe step

Write the valid input stack as a=(a₀,…,aₘ₋₁), rightmost first, with aᵢ≥2 for ordinary positions and aₘ₋₁≥1. The output stack is b. Set b₋₁=6; this is the artificial right-boundary value corresponding to C(4).

At every ordinary even carry position i, the source rule gives
    aᵢ = 2bᵢ − bᵢ₋₁.
At the first odd carry position j (which stops propagation), it gives
    aⱼ = 2bⱼ − bⱼ₋₁ − 5,
    aⱼ₊₁ = bⱼ₊₁ − bⱼ + 3,
    aᵢ = bᵢ for i>j+1.
Indeed, incoming carry c=bᵢ₋₁−2, so r=aᵢ+bᵢ₋₁−4. In the even case bᵢ=r/2+2; in the odd case bⱼ=(r+9)/2 and the addition to the next digit is bⱼ−3. Conversely these formulas force exactly the specified parities and output, provided all reconstructed digits are valid. Thus for fixed b of length M there is at most one same-length predecessor per cut j=0,…,M−2.

A shorter predecessor must be a safe top expansion. Let h=bₘₐₓ (last entry), w=2h+1. The last pair must equal (h+3,h). For any valuation v≥0 the inserted ordinary suffix before this pair must equal
    2^(v−1)w, …, 2w, w
(with empty chain when v=0). The previous length is m=M−v−1≥2; the previous ordinary prefix is recovered by the even inverse formulas, and its former top must be
    aₘ₋₁ = 2^v w − bₘ₋₂.
These conditions are sufficient as well as necessary: they reproduce the even chain, the top input Q=2^v w, and the exact nonhit expansion.

**Uniqueness of the shorter predecessor, even without knowing its length.** Suppose the chain fits for valuation v and for some larger valuation. Then it also fits for v+1. The extra digit is exactly 2^v w, at position m−2 for the v candidate. Its reconstructed top is therefore zero, contrary to validity. Hence only the maximal matching doubling chain can possibly yield a valid shorter predecessor. There is at most one such candidate overall. Together the exact inverse formulas give at most M predecessors. Every valid inverse decreases total mass by exactly eight.

[inverse.js](inverse.js) implements this finite inverse relation. Exhaustive tests over 73,800 valid input stacks of lengths 2–5 with digits at most ten included 876 hits; all 114,548 returned predecessor instances were exact, and a separate census of 73,800 target stacks also found no spurious or multiple shorter inverses. On 30,000 authentic steps, all true predecessors were recovered; 29,998 states had multiple ordinary/total predecessors and 4,457 nongrowth steps nevertheless had a possible shorter predecessor. Maximum authentic inverse fan-in was 14. Thus uniqueness of a growth predecessor does **not** make the full source map invertible, or by itself yield a root decision.

## An absorbing-top flux coordinate

Consider a finite ordinary prefix that was actually born along the root orbit, followed by a top of mass x≥1. Its output signal word has an exact nonnegative mass
    mass(quiet)=0, mass(A(a))=a, mass(C(c))=c+4.
This is the conserved mass of the ordinary-level equations; [FiveWindow.lean](FiveWindow.lean) proves ordinary_mass and runOrd_mass in the local model. The input at the base has mass eight per step. A periodic prefix of ordinary states therefore emits total mass M=8L in a period of duration L.

Define an *absorbing top* which adds the mass of every signal to its state even at carries, rather than expanding. If F(t) is the cumulative signal mass through a carry at time t, its hypothetical top parameter is
    Q(t)=x−2+F(t).
To see this, if the previous absorbed mass is Fprev and current carry is C(c), the true top event would have Q=x+Fprev+c+2; the increment of F is c+4. In particular the first carry has exactly the true Q of the authentic top. Later carries are explicitly counterfactual unless the top is kept frozen at the same depth.

After an eventually periodic lower prefix reaches its periodic phase, each carry phase j has first parameter qⱼ and all its repetitions have precisely
    Qⱼ(n)=qⱼ+nM, n≥0.
The finite transient is checked separately. This converts a periodic fixed-depth infinite power search into independent arithmetic progressions. No simulation of arbitrarily many repetitions is needed.

## Exact power-existence test

Write M=2^a 5^b, possible because the lower-prefix period starts at one and all ordinary period multipliers lie in {1,2,4,5}. For q>0:

1. If v₂(q)<a, then every q+nM has the same valuation v₂(q). The only possible power of two is 2^v₂(q), and because q≥that power and M>0, it occurs exactly when n=0 and q is already that power.
2. If 2^a divides q and b>0 and 5 divides q, every term is divisible by five and no term is a power of two.
3. Otherwise, if 2^a divides q, the progression contains infinitely many powers of two. For b=0 take any sufficiently large exponent k≥a. For b>0, 2 is a generator modulo 5^b: its order modulo 5 is four, 2^4−1=15 has 5-adic valuation one, and the binomial expansion of (1+5^j u)^5 for 5∤u shows v₅((1+5^j u)^5−1)=j+1. Hence the order is 4·5^(b−1), equal to Euler's totient, and every nonzero unit residue q mod 5^b occurs infinitely often as 2^k. Combining with the 2-adic condition by the Chinese remainder theorem gives 2^k≡q mod M for arbitrarily large k, in particular 2^k≥q.

The resulting necessary-and-sufficient test is implemented in [mass-sieve.js](mass-sieve.js). It was compared with an explicit exponent search covering one complete large-power residue cycle for 39,624 small (q,a,b) cases.

A useful parametrized consequence: among top initial masses x modulo 2^a, at most the number of periodic carry phases can permit an arbitrarily large hypothetical power event, since each phase gives only one forbidden residue x≡2−Fⱼ mod 2^a. Divisibility by five may eliminate more. Small power events and transients must still be tested separately.

## Authentic finite-depth results (all future repeats at each fixed depth)

[mass-sieve-35.json](mass-sieve-35.json) stores the exact computation for the first 35 actual top births (including root, last stack length 69). Across 1,365,313 periodic carry phases, there are no large-power-eligible phases, no small-power cases, and no transient power hits. The maximum observed phase valuation is 23. At the last birth (source time 90247333037487966351) the period has 721,028 carry phases and mass 2^74·5^7; the maximum phase valuation is only 19. The first-event Q agrees exactly with the sparse root solver at each birth.

This is an infinite-repeat exclusion for each of those 35 **fixed lower prefixes and frozen tops**, conditional on the exact periodic-word computation, rather than merely a finite-horizon scan. It does not assert that an authentic expanding top remains at one of those depths; after the first carry its new states must be considered. The missing root-specific quantifier is a proof of the same exclusion for every subsequent birth (or a genuine silent trap), or an alternative invariant ruling out the power surface. No universal bound on phase valuations has been proved. In particular, arbitrary initial x can be chosen to make any one phase eligible, so any all-depth claim must use the actual relation between lower prefix history and authentic top birth mass.

Reproduce: `node inverse.js`; `G16_EVENT_LIMIT=5000000 node mass-sieve.js 35`. Both use exact BigInt arithmetic. The above inverse and residue-existence proofs are not yet kernel-checked. The fixed-depth computation does not imply a new local TM Cover.
