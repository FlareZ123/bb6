# G16 mass-word reduction and exact rational parity

**Status:** new kernel-checked grouped-mass arithmetic and finite seed cycles; exact paper-level reduction of the safe uniform cascade to one mass-word iteration; stronger periodic minimum theorem; exact rational first-active formula. No unconditional Cover, no new claim of a hit or permanent trap, no global BB6 verdict. This simplifies the remaining dynamical question after the accepted 16-literal bridge.

## 1. One simple infinite root word, one virgin transduction

Use the uniform cascade of [Agent27](../agent27-g16-carry-stream/UniformCascade.lean), but discard physical timestamps and individual quiet/addition positions. Group all incoming passive mass with the next incoming carry of mass c+4. For group mass u and state x after the preceding group, define e=(x+u) mod 2 and y=(x+u-2+5e)/2. An even group emits active mass y+2; an odd group emits passive mass y-3. The emitted mass is x+u-y in either case. Group all emitted passive mass with the next active emission. This defines a deterministic transduction T_x of finite or infinite grouped words, with initial pending mass 0. T=T_0 is the virgin transduction. Output groups depend only on the grouped input masses, not on timestamps. If there are no later incoming carries, trailing passive input cannot induce a new outgoing carry. The grouping is exact for deciding the presence of a halting carry; timing must be retained separately if primitive score is required.

The base input is constant 8. The first state 9 yields [17] followed by [9,23] forever: two inputs return state 8 with output [17]; every four further 8 inputs returns the same state and output [9,23]. The second state 10 consumes [17,9,23,9,23,9,23,9] and returns state 14 with output [25,18,75]; thereafter [23,9,23,9] returns state 14 with output [64]. These four finite identities and concatenation are proved in [G16MassWords.lean](G16MassWords.lean). Thus the entire remaining virgin cascade starts with

    U_0 = [25,18,75] ++ [64]^omega,
    U_(d+1) = T(U_d).

There is no moving top, no time rotation at births, and no separate special-case expansion in this formulation.

## 2. First-six criterion

Call a grouped word good if its first mass is >=5 and every subsequent mass is >=6 (empty is allowed). U_0 is good. A good virgin input with first mass u != 6 gives state >=3 after the first group; its first even emission has mass >=5, and an odd first emission is positive passive mass. Every later group has u>=6 and x>=3, hence y>=3, all active emissions >=6, and all odd emissions positive. Thus every output word is good. These invariants are kernel-checked for arbitrary finite input length (run_virgin_good).

If instead the first mass is 6, the initial even phase has y=2 and emits active mass 4, precisely natural carry c=0. No earlier signal has activated the next virgin layer, so its zero+zero update is a source hit. The theorem virgin_bad gives the exact emitted head 4. Conversely every first failure in the uniform cascade must arise from such a first-six input: the inductive good-word property prevents any other active mass 4, and passive additions alone cannot fail. This composition uses the faithful uniform-stack bridge of Agent27; the full infinite-source statement here is a paper argument, not yet a new local Lean source theorem.

Consequently G16 safety is equivalent to never seeing first mass 6 in the iterates of this one explicit U_0 under T (if a finite/empty word occurs, keep transducing its finite active groups). A finite word terminates after finitely many virgin lifts: if output length does not drop, all phases were even and total group mass decreases by positive final state; if length drops, only finitely many such drops are possible. An empty word means no further carries, hence no later top event. The iteration can also stop earlier when a first-six input gives a genuine hit. First masses u with u-2 a power of two >=4 automatically force a first-six at a subsequent virgin depth, since even first masses iterate u -> (u+2)/2. This is the old power gate written in the mass-only language.

A useful finite reverse constraint: at the first active output v, if S is the total input mass consumed and y the final state, then S=v+y, v>=y+2, so S<=2v-2. Every parent prefix producing that v is bounded in total mass. In particular v=6 requires exactly one incoming group (two groups have total >=11), hence first input 10. For v=10 the exact possible parent prefixes are [18], [5,12], [7,9], [9,6]. These illustrate why forbidding only dyadic first masses is not inductive. The reverse bound does not yet provide a finite all-depth invariant.

## 3. Entire parity sequence is one rational binary expansion

Let the grouped driver be a finite prefix p followed by a nonempty period w forever. Write

    W(s) = sum_(j<|s|) 2^j(s_j-2),
    H = 2^|w|-1,
    A = H W(p) - 2^|p| W(w),
    D = 5H,
    N = -(H x0+A).

At any phase A/H is the signed rational 2-adic weighted sum of the remaining driver. Consuming u gives exactly A=H(u-2)+2A_next, using the same H also when rotating the periodic word. The doubled update 2y=x+u-2+5e therefore implies

    2 N_next = N - D e,
    e = N mod 2.

Thus e_0,e_1,... are exactly the binary digits of the rational N/D in the 2-adic sense. This identity holds for the entire transient and period, not just for the eventual residue-returning cycle. It uses no 2-adic analysis axioms: the finite identities and code-path factors in [G16RationalParity.lean](G16RationalParity.lean) prove it by integer arithmetic. The parity state can be evolved independently of the mass state after computing N,D.

Several direct consequences:

* First active index (zero-based grouped phase) is k=v2(N+D), unless N+D=0, in which case every phase is odd forever. Indeed during odd steps N+D halves exactly; since D odd, the first odd value of N+D corresponds to the first even numerator. The first_active_factor and permanent_silence theorems are kernel-checked. This generalizes the previous purely periodic first-even formula to arbitrary finite prefix and starting state, in a single valuation.
* If k is finite, set s to the first k+1 inputs, S=sum(s). The final state is y=(x0+W(s)+5(2^k-1))/2^(k+1), and the first grouped output is x0+S-y. The numerator is exactly divisible. Thus first-active location and mass can be computed without stepping through the preceding states. Compressed weighted sums and prefix sums can be used, but materializing a huge N or prefix is not automatically efficient.
* Eventual all-pass holds iff N/D is a nonnegative integer. Eventual all-odd holds iff N/D is a negative integer. If the eventual bit tail is all zero, N_tail is divisible by every 2^j so is zero; if all one, N_tail+D is similarly zero. Conversely when N is divisible by D, its signed quotient evolves by floor division by 2, reaching 0 or -1. This classifies the entire eventual behavior by sign and integrality of one rational, rather than only local fixed-point candidates.
* For the explicit U_0, N=149,D=5; N+D=154 has valuation 1. The first output is 28. This is an exact small illustration, not a new scan of the authentic frontier.

The denominator has bit length comparable to the grouped period length, so this is not in itself a solution to period explosion. One can seek a finite nonzero valuation with truncated weighted sums; a zero residue at a finite precision is NOT a silence certificate. Exact equality or a separate all-odd certificate is required.

## 4. Stronger steady mass divergence

Let M be the minimum grouped input mass of a positive steady period. Over a full cyclic response (possibly several input periods), write d_i=x_i-(M-2). Then

    2d_i=d_(i-1)+(u_i-M)+5e_i.

Every correction is nonnegative. At any cyclic phase the state difference d_i is the weighted mean of all corrections over the cycle with positive weights. Hence d_i>=0 everywhere. If any input exceeds M or any phase is odd, every d_i is strictly positive, hence at least 1 by integrality. Each emitted active mass is x_i+2>=M (>=M+1 in the strict case); adding pending passive mass only increases it. This cyclic floor/strict property is kernel-checked in G16MassWords.lean using nonnegative averaging paths, applied at any rotated cycle boundary.

Therefore in a tower of positive steady grouped periods, their minima are nondecreasing, and strictly increase at each lift except a constant input with all-pass response. If the minima remained bounded in an infinite safe growing cascade, they would eventually be constant, forcing every sufficiently deep input and response into that exceptional regime. [BoundedPeriods.md](BoundedPeriods.md) rules out an infinite virgin constant-tail all-pass chain. Thus the **minimum**, not merely the mean, steady grouped mass tends to infinity. Starting from the base minimum 8, each period expansion is a strict step; since synchronized multipliers are at most 5, M_i>=8+log_5(P_i). The consequence concerns the periodic tails; transient first masses may be much smaller and remain the obstruction to an all-depth safety theorem.

## 5. Evidence and limits

Both new Lean modules compiled locally on 4.36.0-rc2 with exact dependency closure of Std, G16BoundedPeriods and G16BoundedPeriodsTrace. Printed targets have standard axioms only; the seed/cycle identities have no axioms. The rational regression checker compared six million parity bits and 50,000 generated first-output locations/masses to independent direct grouped simulation, including 994 exact silent and 994 exact all-pass prepared states and a 4,096-odd-phase example. This tests the formula, not the authentic depth frontier. Run check_rational_parity.py.

Remaining target: a genuine invariant or finite reverse obstruction for all iterates of the explicit root word, or an exact eventual empty-word certificate. Neither steady growth nor the rational encoding alone establishes that. Do not claim a new Cover until actual source transport and dynamical verdict.
