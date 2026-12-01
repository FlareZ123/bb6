# G16: unbounded eventual periods and vanishing carry density

**Result (paper tower theorem, kernel-checked finite-chain theorem):** In an all-safe G16 orbit with unbounded stack depth, the eventual periods of the successive causal driver streams cannot remain bounded. Along the usual synchronized period chain, the fraction of active phases tends to zero, and mean grouped carry mass tends to infinity. This rules out an infinite deep all-pass constant-period regime, but does not exclude all future power-of-two gates. It is not a new unconditional Cover. The original source-closure bridge is [G16AllOriginal.lean](G16AllOriginal.lean).

## 1. Virgin layers and grouped mass

Use the zero-padded uniform cascade of [Agent27's UniformCascade.lean](../agent27-g16-carry-stream/UniformCascade.lean). A virgin layer starts at state 0, including all passive additions before its first carry. Group those additions with the next incoming carry; write u for total group mass (natural carry c has mass c+4). With state x immediately after the preceding incoming group, define e=(x+u) mod 2. At the end of the group, the new state y satisfies

    2y = x+u-2+5e.

For e=0 the layer emits active mass y+2; for e=1 it emits passive mass y-3. Group emitted passive mass with the next active emission. At either step the emitted mass is x+u-y. Passive additions arriving before the first active input are included in u, not in the initial state.

On a safe source trajectory, every active emission has mass >=5, and all except possibly the first emission of a given layer have mass >=6. Indeed, once a layer emits a carry, the next layer is present, and that emitting layer is permanently nonfinal. The source ordinary-digit invariant (digits >=3, ordinary incoming carries c>=2, preserved by [G16PositiveGrouping.lean](G16PositiveGrouping.lean)) then gives emitted carry c>=2. During the first expansion through virgin layers, carry c=0 cannot be emitted safely into another virgin layer: the zero+zero update is precisely failure. Thus c>=1 at first emission. Grouped masses inherit these lower bounds. This argument uses the original safe orbit, not an unrestricted prepared arithmetic state.

For each fixed layer in an unbounded-depth safe orbit, infinitely many carries pass through it: otherwise after the last such carry no new layer above it could be created, and each individual source step creates only finitely many layers. Every layer above the initial two is virgin.

## 2. Exact finite parity code for a constant-tail driver

Let a virgin input be p followed by M forever, with M>=6, and p a finite list of masses. Trim trailing M entries from p, which changes neither the stream nor the following signed weight:

    W([], M) = 2-M
    W(u::us, M) = u-2+2W(us,M)
    W(p,M) = sum_j 2^j (p_j-M) -(M-2).

Suppose the response is eventually all-pass (e=0 thereafter). After the last odd phase and last nonconstant input, the difference from x=M-2 halves exactly at every subsequent step. Since an integer divisible by every power of two is zero, the state is already M-2 at that point. With E=sum_j 2^j e_j (a finite nonnegative integer), unrolling the doubled equations to the settled state gives

    W(p,M) = -5E.

More generally add the initial state x0 on the left. Conversely if -(x0+W)/5 is a nonnegative integer E, the low bit of E is the forced next parity, by reduction modulo 2. The remaining equation is y+W(rest,M)+5 floor(E/2)=0. Thus successive bits of E are exactly the parity word; after the prefix and all bits have been consumed, the state is M-2. This arithmetic converse requires that the uniform transitions are valid; safety of their emitted masses is a separate condition. It gives the entire settling response rather than a bounded simulation heuristic.

The finite path identity, weight padding, code step, zero-code parity and overshoot arithmetic are kernel-checked in [G16BoundedPeriods.lean](G16BoundedPeriods.lean). The finite exact grouped trace relation, pending-mass conservation, constant-pop lemma and descent dichotomy below are kernel-checked in [G16BoundedPeriodsTrace.lean](G16BoundedPeriodsTrace.lean).

## 3. Finite prefix descent or final overshoot

Suppose a safe virgin response of p M^omega is eventually all-pass and its grouped output is q M^omega, with q trimmed. Take a finite trace ending at x=M-2, zero pending passive output, and including all nonconstant inputs and outputs. Such a trace exists by section 2.

Invert its final constant input M if one exists. The last step cannot be odd: odd phases emit positive passive mass (x+u>=5 implies y>=4). It was even, so its previous state was also M-2. If its previous pending mass was zero, its last output was M and this input/output may be stripped. If pending mass was positive, the preceding phase must be odd (even phases reset pending); its emitted passive mass was at least M-5, so the final output is at least 2M-5>M. That final nonconstant output is the last entry of q. Repeat stripping until this happens or all padding has been stripped.

If no padding remains, the output length is at most |p|. Equality with |q| requires every phase even (one output per input), and the last output then equals the settled state plus 2, i.e. M, contrary to trimmedness. Therefore:

    |q| < |p|  OR  q = r ++ [v], v >= 2M-5.                (D)

This is the exact theorem descend_or_overshoot in the trace module. It holds for every finite witness of settling, not just for small inputs.

## 4. Overshoot rigidity and finite length of an all-pass chain

Suppose the latter branch of (D) holds and the next virgin layer is also eventually all-pass. Let delta=v-(2M-5)>=0 and l=|r|. Then

    W(q,M) = -3 + sum_{j<l} 2^j (r_j-5) + 2^l delta.

All r_j>=5, so W>=-3. The next parity code W=-5E<=0 forces W=0, E=0. Thus this next response passes every carry from the start. If r is nonempty, its first input u is even and its first output mass (u+2)/2>=5, hence u>=8. All subsequent members of r are >=6. The weighted excess can equal 3 only in two cases:

    q=[2M-2]          or          q=[8,2M-5].

For l=0 the excess is delta=3; for l=1 the first excess is >=3, forcing u=8 and delta=0; for l>=2 the excess is >=3+2>3. The forced all-even lifts of the two exceptional inputs are respectively pure constant M and [5] M^omega.

Neither of these two latter inputs can have TWO consecutive safe eventually all-pass virgin responses:

* Pure M: W=2-M, so M=2 mod 5 and M>=7. The first response has a nonzero parity code. By (D) its output ends in an overshoot. For another all-pass lift that output would have to be one of the two exceptional forms above. All states of an eventually all-pass pure M response are <=M-2: a strict excess above M-2 survives every constant-input update. If the first output is 2M-2 and settles, conservation after n>=1 inputs gives nM-(M-2)=2M-2, i.e. (n-1)M=2M-4, impossible for M>=7. If the first output is 8, n>=2 implies mass >=M+2>8, and n=1 gives (M+2)/2=8, i.e. M=14, inconsistent with the residue.
* [5] M^omega: W=7-2M, hence M=1 mod 5. The initial odd phase yields state 4 and pending passive mass 1. Its output cannot be pure M: stripping all trailing constant phases would leave a trace through [5] alone with zero pending, impossible. Hence by (D) its output ends in an overshoot. If the first output settles at 2M-2, after the initial 5 and n>=1 constants conservation gives (n-1)M=2M-9, impossible for M=6 and for M>=11. If the first output is 8, n>=2 implies mass >=M+7>8 (state <=M-2 after the first input), and n=1 gives M/2+4=8, i.e. M=8, inconsistent with the residue.

The four arithmetic impossibilities and classification of exceptional shapes have kernel proofs in G16BoundedPeriods.lean. Their exact composition, including the executable trace bridge, trimming, constant-tail cap, both special-case two-lift exclusions, the rank induction, and the impossibility of an infinite sequence of settled lifts, is now kernel-checked in [G16AllPassChain.lean](G16AllPassChain.lean), especially `chain_bound` and `no_infinite_settles`.

Consequently any chain of consecutive virgin eventually all-pass lifts with fixed eventual constant grouped mass M is finite, and has length at most |p|+3 from the initial trimmed prefix p: strict descents until the first overshoot, at most one more lift to a special input, and at most one further lift. All masses must satisfy the safe-emission bounds of section 1. This is a uniform finite bound in the input prefix length, not an observed bound.

## 5. Application: period divergence and sparsity

Assume an all-safe orbit of unbounded depth. Each causal driver is ultimately periodic, with positive active count in its periodic part, by the finite-level periodic theorem and section 1. Choose synchronized periods P_i recursively starting with the base input P_0=1. The period multiplier is in {1,2,4,5}. Thus P_i divides P_(i+1). If P_i were bounded, they would eventually all equal some P. In this constant-period tail the positive counts k_i of active phases are nonincreasing: no child can emit active except on a parent active phase. Hence they eventually equal a fixed k. At every sufficiently deep lift, all periodic incoming active phases therefore pass, with identical phase positions in the synchronized P-period.

Write u_j for the k cyclic incoming grouped masses and v_j for the outgoing grouped masses, including the wraparound groups. With every phase even and no emitted passive mass, v_j=y_j+2, and

    2v_j = v_(j-1)+u_j
    (2^k-1)v_j = sum_{h=0}^{k-1} 2^h u_(j-k+1+h).

Each v_j is a positive weighted average of all k incoming masses. For a nonconstant integral vector, its minimum increases strictly and its maximum decreases strictly, reducing integer range by at least 2. After finitely many more lifts, all grouped masses are constant, with conserved periodic mass k M=8P and M>=6. All deeper virgin layers would then form an infinite chain of the kind excluded in section 4. Contradiction.

Therefore P_i tends to infinity. Furthermore [PeriodicCarryMultiplicity.md](PeriodicCarryMultiplicity.md) gives k_(i+1)<=k_i for period multiplier 1, <=(3/2)k_i for multiplier 2, <=(5/2)k_i for multiplier 4, <=3k_i for multiplier 5. For each of these ratios r and multipliers m, r^4<=m^3. Induction from the single base active phase gives

    k_i^4 <= P_i^3,
    k_i/P_i <= P_i^(-1/4).

Hence the steady active density tends to zero, and the conserved mean grouped mass 8P_i/k_i tends to infinity. The proof does not assume numerical period observations or scan the known finite authentic event stream. It distinguishes the finite-depth silent alternative from an unbounded growing orbit, but not the nonhalting growing alternative from a future hit.

## 6. Reproduction and precise boundary

Locally compiled with Lean 4.36.0-rc2 (b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a), using the local modules and Std:

    lean -o G16BoundedPeriods.olean G16BoundedPeriods.lean
    LEAN_PATH=. lean -o G16BoundedPeriodsTrace.olean G16BoundedPeriodsTrace.lean
    LEAN_PATH=. lean -o G16MassWords.olean G16MassWords.lean
    LEAN_PATH=. lean -o G16AllPassChain.olean G16AllPassChain.lean

All printed targets used only propext, Classical.choice, Quot.sound or subsets, with no sorryAx/native_decide. The end-to-end periodic-tower corollary and the source emission-mass argument in section 1 are paper proofs; the source-to-abstract tower composition remains to be done, but the infinite constant-tail chain contradiction itself is now kernel-checked. No CI acceptance for these new files is claimed.

Run check_bounded_periods.py for independent deterministic arithmetic regressions. It checked 118,580 input prefixes/tails (including the exceptional cases, exhaustive short small-mass prefixes and seeded longer words). Longest observed chain: four lifts, p=(8,14,14), M=13. Tests support the lemmas, but are not the theorem.

Next: exploit the required unbounded period growth and diminishing active density to constrain authentic halting-gate residues or obtain a permanent trap. Do not equate sparsity with safety: infinitely many sparse active phases remain possible.
