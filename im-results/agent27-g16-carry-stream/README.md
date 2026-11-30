# G16: exact hierarchical carry streams and modulus-five period rigidity

**Status:** exact arithmetic reformulation and reproducible new finite orbit evidence for the common G16 stack map. No all-time halt/nonhalt verdict. The upstream Rocq theorem transports the hit predicate to 16 literal six-state machines; local source transport remains open. Local Lean source proofs are separately tracked below.

Pinned external specification: [Spec.v](https://github.com/Yeyito777/bbchallenge-discoveries/blob/8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b/bb6-reductions/g16/rocq/theories/Spec.v), [upstream reduction](https://github.com/Yeyito777/bbchallenge-discoveries/tree/8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b/bb6-reductions/g16). The common orbit starts at [9,10], rightmost run first; the reported upstream direct run reached 2e10 map steps. A top event with parameter P is a hit exactly when Q=P+2 is a power of two. H131, H421, H422 collectively contain the 16 tables. No native table proof is claimed here.

## 1. Exact sparse event semantics

For ordinary level state x, incoming signals are quiet, addition A(a), or carry C(c), where c is the previous r/2 (the implementation uses signed offset k=c-2). Quiet leaves x unchanged; A(a) adds a and emits quiet. For C(c), set r=max(0,x+c-2) as in the upstream Nat specification. If r is even, replace x by r/2+2 and emit C(r/2). If odd, replace x by (r+9)/2 and emit A((r+3)/2). At the rightmost level the incoming stream is always C(4), since r=x+2. At the top, quiet/add act normally and the first incoming C(c) gives P=x+c and Q=P+2.

For a nonhit, write Q=2^v w with w odd >=3. The top's new entries in rightmost-first order are Q/2, ..., Q/2^v, (w+5)/2, (w-1)/2. The first v+1 entries are now ordinary and the final one is the new top. This follows exactly by substituting Q=P+2 into the source top recursion, which halves Q at each even stage and splits at the odd stage. Lower ordinary levels are causally independent of upper states, so their output stream can be reused after the top grows.

A finite input word needs only its duration, carry times, the sum of addition amounts between successive carries, carry values, and trailing addition sum. An ordinary level transduces this word exactly: between carries the state accumulates the sum and emits quiet, while each carry uses the displayed rule. Concatenation adds the trailing sum of the left word to the first carry's preceding sum in the right word (or accumulates the trailing sum if no right carry exists). A suffix may be taken immediately after any carry, the only cut used by the top-event algorithm. Thus there is no ambiguity from discarding individual addition timestamps.

If an input stream is prefix U followed by a repeated nonempty-duration word W, process U once. If W contains no carries, the output forever after U is quiet (even if the ordinary level grows indefinitely). Otherwise the boundary state after W has a bound x' <= floor(x/2)+K, for K the sum of addition amounts and c+9 over carries in W. Each carry contracts by at least this bound and noncarrying steps are additions. Therefore a boundary state x <= B remains <= B for B=max(initial boundary x,2K), so some boundary state repeats. Determinism proves the corresponding output words repeat forever. This establishes eventual periodicity of each ordinary output stream without assuming it from the measured periods.

The first carry in a prefix, or failing that in its repeated period, gives the next top event exactly. If both lack carries then the upper stack never again has a top event; combined with a checked nohit prefix this would prove nonhalting. A resource cutoff is NOT such a trap.

## 2. Modulus-five structure (unbounded arithmetic theorem)

For ordinary x>=2 the Nat subtraction does not clip, even if c=0. All newly created ordinary entries are >=3 and every ordinary update preserves x>=2. Consequently a carry satisfies the exact identity

    2x' = x+c+2 + 5*((x+c) mod 2).
    x' mod 5 = 3*(x+c+2) mod 5.

Quiet/add give the identity/translation modulo 5. On a fixed input word W with N carries the state map F therefore induces the affine permutation r -> (3^N r+b) mod 5.

**Residue-class monotonicity.** If y>=x>=2 and x=y mod5, then a carry preserves both the residue equality and the order: if unequal, y-x>=5 and the two parity correction terms differ by at most 5. Addition and quiet also preserve both. So F is order-preserving between each residue class and its image class.

**Exact period multiplier.** Suppose an eventual boundary cycle of F has least period d. Its residue cycle has least period e dividing d. The map F^e is order-preserving on the starting residue class. A periodic orbit of a monotone self-map of a totally ordered set is a fixed point: any strict first move would propagate a strict inequality back to the original point. Thus F^e(x)=x and d=e. Over F5 a nonzero affine multiplier different from 1 has a unique fixed point and is conjugate to multiplication by that multiplier (order dividing 4); multiplier 1 gives a translation of order 1 or 5. Hence each ordinary-level eventual period is the input period multiplied by **1, 2, 4 or 5**. This is a theorem about the boundary state and a valid output period, not a claim the latter is necessarily the minimal time period.

In particular an eventual output cycle cannot require an arbitrary empirically guessed multiplier. The proof assumes the incoming stream is already periodic and includes the ordinary-state lower bound; it does not imply the entire dynamic stack is eventually periodic.

## 3. Exact quotient and trap characterization

Write x=5q+r, 0<=r<5. For C(c), let r' = 3(r+c+2) mod5 and K=(r+c+2-2r')/5 (an integer, possibly negative). The identity above gives

    2q' = q+K+e, e=(q+K) mod2,
    q' = ceil((q+K)/2).

An addition A(a) sends r'=(r+a) mod5 and q'=q+floor((r+a)/5). The sequence of residues is independent of q. Integer shifts and the identity ceil((ceil(X/D)+k)/2)=ceil((X+kD)/(2D)) for integer X,k and positive D show that a word of N carries, for any fixed starting residue, acts by a single ceiling contraction

    q' = ceil((q+B)/2^N),

for a signed integer B determined by the word and starting residue. One can compute B sequentially: start D=1,B=0; addition quotient shift k adds Dk to B; a carry with K adds DK to B and doubles D. At residue-return boundaries with D=2^N>1, a fixed quotient is characterized by

    B <= (D-1)q <= B+D-1.

Therefore there is one fixed integer quotient unless B is divisible by D-1, in which case there are two adjacent candidates. Restrict to valid ordinary x>=2. Since the initial residue returns and the full word is repeated, these are all possible fixed states in that residue class.

Moreover the carry parity bits e_i in processing order, weighted by 2^(i-1), satisfy

    D q' = q + B + E,   E = sum_i 2^(i-1)e_i, 0<=E<D.

At a fixed point E=(D-1)q-B. The output is entirely carrying iff E=0 and entirely noncarrying (all odd) iff E=D-1. Thus an all-odd periodic trap is possible only on the upper of the two adjacent fixed quotient candidates when B is divisible by D-1. The lower candidate is the all-even output cycle. For a single fixed residue-return word a mixed-parity cycle corresponds to the unique intermediate residue E. This is an exact criterion, not a probabilistic estimate. It does not assert that the authentic trajectory reaches the upper fixed candidate, or that one exists at any authentic level.

A related useful normal form uses shifted ordinary coordinates z=x-3. When carry propagates from updated lower level z_prev, the next ordinary z satisfies 2z'=z+z_prev+5e; e=parity(z+z_prev). If e=1, the next higher level receives addition z'; if e=0 it receives a carry. At the rightmost level the boundary z_prev=3. At a top event Q=x_top+x_penult' (equivalently z_top+z_penult'+6). This may help formulate further invariants.

## 4. Computed prefix and reproducibility

- `accelerate.js`: initial exact compressed-word implementation; reproduces all 15 published events.
- `sparse.js`: sparse carry-word implementation. `node sparse.js 35` with `G16_EVENT_LIMIT=5000000` reproduces [top-events-35.json](top-events-35.json): 35 events through t=300394941754877738191, with 4,335,660 individual ordinary carry transformations at that event. The 35th value is P=925395755306217076599.
- `hybrid.js`: fix a known periodic anchor and execute only its carries through the upper dynamic tail, using a separate direct stack implementation. `node hybrid.js 34 10000000 6000000` reproduces [top-events-42.json](top-events-42.json). There are 42 top events and no hit through **2558421964123419594293004430** macro transitions; the 42nd event is t=36766525393085439591471543, P=47025042897810913124897710. The anchor is at the state after event 34 (t=90247333037487966351, stack length 69), with repeated lower stream of duration 184467440737095516160000000, 721028 carries per period. The 10M-carry limit is an ordinary finite cutoff, not a trap. The horizon is the number of transitions strictly before the next unprocessed anchor carry, or the last completed boundary.
- Times t are 1-based transition numbers, so topP(orbit(t-1))=Some P. No hidden floating-point arithmetic: all state, timing and carry values are BigInt. Counts used as array indices or resource bounds are small machine integers.
- The first 15 event pairs (t,P) agree exactly with the upstream report. The first hybrid event agrees with sparse lifting. Beyond these, the trace is new computational evidence conditional on the faithful model and correct implementation, not a kernel-certified finite prefix. No extrapolation or primitive-step bound.

## 5. Current finite computational frontier

**53 top events; no hit through 204640800777807909076459407982096 macro transitions.** The latest period-cache continuation [run 46335012421](https://github.com/FlareZ123/bb6/actions/runs/46335012421) has artifact 15339928062 (SHA-256 49f42e6e3cc62657b4fc83f2253a15e0e054e7506040dba7666b582f41d7d75a), fixed anchor depth 71, 99,996,753,912 logical carries and a complete period-13,867 checkpoint. The earlier 51-event result below is retained as an independently reproduced predecessor. This is the successful [native CI run 46328114913](https://github.com/FlareZ123/bb6/actions/runs/46328114913) and [exact committed trace](native-run-46328114913.json). The earlier [46-event native run](native-run-46327597288.json) reaches 511633550085092486608285145526 transitions. The native implementation uses signed checked 128-bit arithmetic, fused sparse lifts, exact mass conservation checks, and direct anchor-carry replay when materialization caps are reached. It agrees on all 42 preceding JS event tuples; the larger run agrees on all 46 earlier native tuples. Final event 51: t=15388595472562699340665369151631, P=58433237377358505849839460489139, m=104, odd=58433237377358505849839460489141. The 10-billion direct carry limit is a finite cutoff, not a permanent trap. Last materialized anchor depth 71, period 14757395258967641292800000000, 7211131 carries.

- [WindowAndGate.md](WindowAndGate.md) derives a five-consecutive-state window map with scalar minimum recurrence, exact adjacent-minima all-carry/all-odd endpoint criterion, conserved signal flux, and binary positional top gate.
- [PositionalRecurrence.md](PositionalRecurrence.md) derives exact piecewise-linear cumulative-sum dynamics and the single power-of-two stopping surface. The valid safe-prefix stack has sum 19+8n at source state index n. `positional.js` implements the new recurrence directly; `node positional-test.js 30000` reproduces the state-by-state crosscheck against separate direct source arithmetic (8 events, no hit).
- [window-probe-68.json](window-probe-68.json) and `window-probe.js` classify the first 68 authentic materialized input periods; only levels 1,3,4 have adjacent fixed window minima, and no authentic boundary is the upper trap. Levels 5–68 have unique fixed window minima. This rules out all-odd periodic responses for those particular input words, not for arbitrary deeper levels.

## 6. Multi-birth modular exclusion (new, 30 November)

[MultiBirthCylinders.md](MultiBirthCylinders.md) extends the fixed one-birth affine suffix to a finite chain of safe births. Dyadic slope propagation through all intermediate expansions preserves the whole itinerary for every sufficiently divisible nonnegative parameter. Odd-modulus projection tests divisibility of the final affine coefficient without ever constructing the large coefficient. The exact code and receipt are [multi-birth.js](multi-birth.js) and [multi-birth-35.json](multi-birth-35.json): within the same odd-modulus cutoff 4095, single-birth tests exclude 11/34 post-seed gates, while spans up to eight births exclude **31/34 (events 5–35)**, with 223 exact time/gate comparisons and 4,716,477 modular mass checks. This excludes infinite prepared families for the computationally identified fixed words, not arbitrary lower words or all authentic births. Agent 8's separate one-birth even-modulus and larger-factor exclusions remain applicable. The generic natural-number symbolic certificate semantics [MultiBirthAffine.lean](MultiBirthAffine.lean) passed [run 46413484375](https://github.com/FlareZ123/bb6/actions/runs/46413484375). The concrete event-5 prepared cylinder [Event5Cylinder.lean](Event5Cylinder.lean), w=13+2^24 z and Q=1292+24734409 z, passed [run 46415379048](https://github.com/FlareZ123/bb6/actions/runs/46415379048); its final gate observation does not assume the final valuation. These are exact arithmetic source certificates for the given fixed grouped input, not root reachability. The main missing theorem is a root-reachable invariant guaranteeing one of these obstructions at every future birth.

## 7. Uniform periodic-driver family classification (new, 30 November)

[PeriodicPairClassification.md](PeriodicPairClassification.md) proves the exact converse of the finite Mersenne test and a new finite classification theorem across all prepared pairs (x,x−3), x>=4, for any fixed ultimately periodic driver. The set of possible first-even indices is a bounded finite initial range plus at most one explicitly calculated exceptional index per period phase. Purely periodic drivers have no late exceptions. The exact separation coefficient has a factor 2^r times an odd integer. [periodic-pair.js](periodic-pair.js) checked 44,944 exact forward gate and first-even calculations; [periodic-pair-fast.js](periodic-pair-fast.js) reduces the large-word classification to streaming bit patterns. [periodic-pair-root-35.json](periodic-pair-root-35.json) is the reproducible classification of all 34 authentic prepared drivers after the geometric birth runs were absorbed below the pair. Births **19, 26, 34** have completely empty candidate sets, i.e. no pair of any size under those fixed infinite drivers can hit at its next carry. [Compact witnesses](periodic-pair-empty-witnesses.json) need only 66+53, 91+64, 95+75 grouped masses respectively, given the actual periodic descriptions and mass bounds. The signed separation [run 46417145140](https://github.com/FlareZ123/bb6/actions/runs/46417145140), weighted periodic resonance [run 46419751851](https://github.com/FlareZ123/bb6/actions/runs/46419751851), and finite bit obstruction [run 46419758915](https://github.com/FlareZ123/bb6/actions/runs/46419758915) all passed source closure and target axiom audits. The authentic periodic-driver construction is still computational. [PairClosureCounterexamples.lean](PairClosureCounterexamples.lean) also passed [run 46418137383](https://github.com/FlareZ123/bb6/actions/runs/46418137383); the empty current prepared-pair criterion is not inductive across arbitrary new drivers. This is a universal-in-parameter arithmetic result, not a verdict about all subsequent births.

## 8. Fixed-depth flux and uniform response exclusion (new, 30 November)

[FixedDepthFlux.md](FixedDepthFlux.md) uses cumulative signal mass to classify every hypothetical future carry gate at a frozen level: Q_j+nS, with S=8 times the exact lower period duration. The finite prefix and first period need literal power checks; nonzero residues modulo D=2^v2(S) exclude all higher powers in every later period. [fixed-depth-flux-69.json](fixed-depth-flux-69.json) establishes this for **all 69 consecutive installed levels**, including intermediate geometric runs. The period response proof [FixedDepthFlux.lean](FixedDepthFlux.lean) passed [run 46419766425](https://github.com/FlareZ123/bb6/actions/runs/46419766425). A further uniform certificate applies to every possible periodic local state response to a fixed parent driver: synchronized periodic states differ by at most five, so if the reference collapsed gate has distance >5 from a multiple of the parent D at every incoming carry, all such responses exclude high powers. [fixed-depth-window-68.json](fixed-depth-window-68.json) establishes this sufficient condition for **66 of 68 lifts**, exactly depths 4–69. [FixedDepthWindow.lean](FixedDepthWindow.lean) synchronized contraction passed [run 46420507347](https://github.com/FlareZ123/bb6/actions/runs/46420507347). Both are conditional on the actual computed parent descriptions; neither proves safety of all future depths. Other initial pairs with the same mass 19 can hit after earlier depths passed the exclusion, so root-specific reachability matters. This is the most promising new induction target; do not merely run longer finite searches.

## 9. Lean evidence and next steps

`CarryStream.lean`, `ModFive.lean`, and `FiveWindow.lean` compiled successfully in [run 46328316253](https://github.com/FlareZ123/bb6/actions/runs/46328316253), with all 21 printed theorem axiom profiles restricted to propext, Quot.sound, Classical.choice. The overall workflow status was failure because the omitted theorem suffix was interpreted as ".never" by the shared audit step; the source compilation and all printed axiom reports succeeded. Likewise `WeightedGate.lean` compiled with three standard-axiom reports in [run 46328320944](https://github.com/FlareZ123/bb6/actions/runs/46328320944), with the same suffix-audit configuration error.

**Successful source-closure and target axiom audit:** [run 46328851915](https://github.com/FlareZ123/bb6/actions/runs/46328851915), root `OrbitInvariant.lean`, theorem `Agent27.G16.global_safe_iff_power_avoidance`. It proves

    (forall n, Safe (sourceOrbit n)) iff
    (forall n j, weighted (sourceOrbit n)+6 != 2^j).

The proof includes safe-prefix stack validity, exact total mass, the reverse weighted gate, and induction to the first hit. This is an unbounded arithmetic equivalence, not a proof of either side. The source model is the local faithful arithmetic translation of the pinned external Rocq Spec.v. Source transport to local TM Covers remains open; the finite search trace is not a kernel-certified prefix.

Next decisive targets are an actual hit or proof of all-time weighted power avoidance (perhaps via the positional recurrence), or a true permanent silent level reached on the authentic orbit. Avoid repeating finite scans with only small horizon gains unless new arithmetic structure or compression warrants it. No reduction in the global residual Cover count is claimed.
