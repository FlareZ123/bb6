# Exact primitive clock and score-bounded fatal-index reduction for #746

**Status (2026-12-03): source-accepted counted clock and conditional maximality reduction.** For the live literal `1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA` (community H484), if the blank-root computation ever halts at fatal reset index N, its standard primitive step score T obeys

    (64/3)(4^N-1) + 16*2^N - 2N + 12 <= T <= 48(N+6)4^N.

The upper bound even allows one extra blank-delay step. It covers arbitrarily long finite reset trajectories, not merely a simulated prefix. On prepared fatal paths the order N*4^N is sharp. The exact reset clock below also permits evaluating the true primitive cost without executing its individual tape steps. These results reduce the weighted maximality obligation to excluding sufficiently *late* fatal indices, a weaker goal than nonhalting. The stronger compulsory last-edge theorem gives T>=34*4^N at N>=5; the source-accepted conditional weighted Cover and final champion-stage comparison are in [ChampionScoreWindow.md](ChampionScoreWindow.md). No late-fatal exclusion, root verdict, unconditional weighted Cover, or global decrement follows yet.

## 1. Counted source macros

Use the physical source configurations C(a,b) = 0^infty E> (10)^a 1^b 0^infty, where b is the actual positive number of trailing ones, not the shifted Lean constructor argument. The exact source is [Cryptids @ c86f1586](https://github.com/google-deepmind/cryptids/blob/c86f15861709b76042998c5211c7b2f83991621b/BusyBeaver/BB6/M_1RB0LF_1LC1RA_0RE0RD_HHH1LE_1LF1RC_1LC1LA.lean); its uncounted reachability rules are already checked by the upstream kernel. The counted proof refines their actual tape paths to ordinary-transition counts. A missing D0 transition is counted separately as one final query for the standard BB step score.

The four source shift lemmas have counts E-right=2a, B-right=2n, A-left=2n, F-01-left=4a, by inspecting one repeated pair and inducting over the number of pairs. For C(a,1), the E shift is followed by 3 fixed transitions, the F shift, and the 18-transition suffix whose queried slots are

    F0 C1 D1 E0 F0 C0 E1 C1 D1 E0 F1 A0 B1 A1 F1 A1 F0 C0.

Thus C(a,1) -> C(2,2a+2) has cost 6a+21. C(a,2) executes exactly 2a+2 ordinary transitions and queries D0.

For b>=3, C(a,b) enters P(a,0,b) in 2a+5 ordinary moves. In P(k,n,p), the head is A facing left, with k remaining pairs to its left, n completed pairs and p actual ones to its right. The source induction consumes one remaining pair at a time. At k>0 the initial A0 and B sweep take 1+2n; the fixed B/A/F connector takes 3 transitions for p>=2, or 7 for p=1; the A-left sweep takes 2(n+1). At k=0 the A-left sweep instead takes 2n and the final A1,F0,C0 connector adds 3. This gives the entire exact clock:

| Condition | Next configuration | Ordinary cost |
|---|---|---:|
| k>0, p=1 | P(k-1,n+1,3) | 4n+10 |
| k>0, p=2 | P(k-1,n+1,1) | 4n+6 |
| k>0, p>=3 | P(k-1,n+2,p-2) | 4n+6 |
| k=0, p=1 | C(n+1,3) | 4n+11 |
| k=0, p=2 | C(n+1,1) | 4n+7 |
| k=0, p>=3 | C(n+2,p-2) | 4n+7 |

All cases follow the same physical paths as the named source lemmas `cfg_P_succ_*` and `cfg_P_zero_*`; no symbolic query is being mistaken for a primitive step.

### Constant-number-of-arithmetic-operations evaluator

Take q=min(a,floor((b-1)/2)), n=2q, p=b-2q, r=a-q. The first q normal P iterations cost 4q^2+2q. If r>0 and p=2, add 4n+6 and replace (n,p,r) by (n+1,1,r-1). Any remaining r>0 starts at p=1; write r=2s+e. Its pairs cost 8sn+12s^2+8s, replacing n by n+3s. If e=1 add 4n+10, increment n, and replace p by 3. Finally add 4n+11 if p=1, or 4n+7 otherwise, and use the k=0 output row above. Add the initial 2a+5. This evaluates the count exactly even when the integers are huge.

The bound n_i<=2i in the P path gives

    cost(C(a,b>=3)) <= 2a+5 + sum_{i=0}^{a-1}(8i+10) + 8a+11
                    = 4(a+2)^2.

For b>2a+2 the normal sweep never enters p=1 or p=2 and costs exactly 4a^2+12a+12. For b=3 the same P recurrence gives, with q=a+3,

    cost(C(a,3)) = 3q^2 - 4q - 3*[q odd].

For completeness, write a=2m or 2m+1. The P path starts at p=3; each pair of iterations p=3 then p=1 increases n by 3 and costs 8n+24. The exact totals are 12m^2+28m+12 and 12m^2+40m+32 respectively.

## 2. Exact first-reset cost

Write h for the reset height C(h,1), and k for the least natural with h+k+5 < 8*2^k. This is the established level function in [FullReturn.lean](FullReturn.lean). The initial C(h,1) costs 6h+21. At sweep stage j use A_j=4*2^j-2, physical b_j=2h+2j+10-8*2^j. For j<k these are enabled high sweeps, each costing

    W_j = 64*4^j - 16*2^j + 4.

Hence their sum is exactly 64(4^k-1)/3 - 16(2^k-1) + 4k. At j=k use the exact C(A_k,b_k) evaluator from §1. If this halts, add 1 for the undefined D0 query. Otherwise the even return is already a reset, and the odd return enters C(a0,3) with q0=a0+3.

For the odd drain, let q_t=(3/2)^t q0 be the first odd value (t=v2(q0)); the successive q_i are even for i<t, and the final reset height u satisfies 2u+5=3q_t. Summing the exact b=3 clocks gives

    drain(q0,q_t) = (27*q_t^2-12*q0^2)/5 -12*q_t+8*q0-3.

Indeed sum q_i^2=(9*q_t^2-4*q0^2)/5 and sum q_i=3*q_t-2*q0. The drain count is strictly less than (3/5)*(2u+5)^2. The physical blank reaches C(0,3) in 7 ordinary transitions, then C(2,1) in 12, so the exact blank-root prefix to reset height 2 costs 19. Composition gives the exact primitive score of every finite root path, provided its terminal reset is reached.

At a fatal reset height F(N)=4*2^N-N-4 the last stage is C(A_N,2). Including the undefined query, the entire final block costs

    L(N) = (64/3)(4^N-1) + 16*2^N - 2N + 12.

This is an unconditional lower bound on the score of any blank halt at N.

## 3. Amortized clock bound for all finite fatal paths

The source-level rank in [Agent 7's SweepQuadraticRank.lean](../agent7-746-bitsweep/SweepQuadraticRank.lean) is strictly increasing on every genuine reset, with only k+4 available integer values at a given level k. Consequently at most k+4 successful reset sources can occur at that level. By strict height growth and the lower gate at a fatal level, every successful source before a fatal F(N) has k<N.

For any successful reset from level k, its cost *excluding* any odd drain is at most 134*4^k: the initial C(h,1) contributes <=48*2^k, and the sweeps through stage k contribute <=64 sum_{j=0}^k 4^j <= (256/3)*4^k. These estimates follow from h+k+5<8*2^k and §1. Thus the sum over all successful sources is <=(134/3)(N+3)(4^N-1).

For the odd drains, use x=2h+5. The established exact reset recurrence is

    x' = 3^v(x+16*2^k+2k+5)/2^(v+1),  v>=0.

Every odd reset has v>=1 and x<16*2^k, so x'>(3/2)x. Intervening even resets strictly increase x. Therefore the squares of all odd reset endpoints sum to at most (9/5) times the square of the final endpoint. At a fatal reset x_final=8*2^N-2N-3 <8*2^N. By §2 the total odd drain cost is strictly less than (27/25)*x_final^2 <70*4^N. This is the important amortization: an arbitrarily large individual odd drain is charged to its output, not bounded by the source level alone or multiplied by the number of earlier resets.

The terminal cost is <=50*4^N, and the initial prefix is 19. Even allowing one blank-delay step, we obtain

    T+1 <= 20 + (134/3)(N+3)(4^N-1) +120*4^N
         <= 48(N+6)4^N.

The last inequality follows by expanding: 134/3<48 and 20+134+120=274<288. No assumption of typical valuations, bounded same-level depth, or finite prefix is used.

### Sharpness on prepared fatal paths

For N sufficiently large let p=2^N, c=2N+3 and m=N-ceil(log2 c)>=1. Put u_j=4p+N-1-c*2^j for 0<=j<=m. Then u_0=F(N), and for every 1<=j<=m, c*2^j<=p implies u_j lies in the strict nonfatal band of level N-1; the upper band follows from j>=1. Its source parity is even, and its exact even reset is

    4*2^(N-1)+(u_j+N-1)/2 = u_(j-1).

All m sources at level N-1 are genuine, even though no blank-root reachability is asserted. Each includes the high sweep at j=N-2 with cost W_(N-2)>=3*4^N. Thus the prepared fatal path starting at u_m costs >=3m*4^N = Omega(N*4^N). The rank-based order cannot be improved to O(4^N) uniformly over all prepared fatal trajectories. These rays exist also for N in the surviving congruence sectors. They are a concrete obstruction to any rank-only crossing barrier.

## 4. Reduction to a score-relevant fatal range

Let b_0=63 and b_(i+1)=2^b_i-1. From the [source-certified champion formula](../../results/2026-11-24-champion-exact-attainment.md), the seventh decrement of its first countdown alone costs at least 4^b_6 (because 6*4^b-9b >=4^b for b>=1). Define the exact integer

    K = b_6 - ceil((b_5+7)/2).

If N<=K, then N+6<=b_6+6=2^b_5+5<=2^(b_5+1), so 48(N+6)<=2^(b_5+7)<=4^ceil((b_5+7)/2). Hence T+1<=4^b_6<=the champion score. No astronomical integer needs to be expanded.

The [reconstructed roster crosswalk](../agent19-hard-root-crosswalk/community-canonical37-advisory.json) identifies this exact literal as H484, singleton, Raw10, canonical index 6, D0 only, all 11 ordinary rows queried by t=14, and maximal finite blank delay zero. This is advisory routing until a source-checked consuming Cut. The bound above already permits one additional delay. The remaining obligation is to exclude blank-root fatal indices N>K, not necessarily every fatal index. The stronger already checked finite-prefix exclusion N<=1,554,323 is independent and does not settle that upper tail.

## 5. Reproduction and limits

Run `node primitive-clock.mjs` (no dependencies). Exact regression: 5,950 direct tape simulations for all 0<=a<50 and 1<=b<120, 20,000 independently accumulated reset clocks, 76 prepared inverse rays N=5..80, and 1,000 actual root resets (final level 767, accumulated cost bit length 1543). The executable uses exact BigInt counts and the raw literal for its tape simulation. No external approximate timing is used.

Local shell/Python execution failed with ClientError in this invocation; regression executed in connected JavaScript. The uncounted source macros and rank are existing verified results, but this refinement is presently paper arithmetic, not a counted Lean bridge. Next: formalize counted versions of the physical shift/P macros, connect the clock bound to the Raw10 one-hole weighted leaf, and find a genuine root-specific obstruction to terminal indices N>K. A finite check of the actual first crossing at astronomical K is not a useful certificate by itself.


## 6. Counted source semantics

[PrimitiveClockSource.lean](PrimitiveClockSource.lean) and [PrimitiveClockArithmetic.lean](PrimitiveClockArithmetic.lean) now compile with local Lean 4.36.0-rc2 against a locally reconstructed Frontier module containing the exact relevant original definitions (Machine, Config, applyMove, rawStep, run, blank, HaltsAfter). The view_run and halts_iff theorems commute with that raw semantics for *every* step count, not just finite tests. All shift, C/P transitions, rootReset=19, evalC_sound, evalC_upper, high sweep and both b=3 parity formulas are kernel-checked; printed axioms are only propext, Quot.sound, and Classical.choice. The original Frontier import and full reset/trajectory amortization are now checked, see sections 7–8. The exact full source closure, including all subsequent proof modules, was accepted in CI 47074879956.


## 7. Counted reset and full-run amortization — source accepted

[PrimitiveClockReset.lean](PrimitiveClockReset.lean) proves the exact core and terminal clocks and the arbitrary-length odd drain, including its geometric quadratic budget. [PrimitiveClockPotential.lean](PrimitiveClockPotential.lean) replaces the paper rank sum with a single increasing potential. At band k put D=8*2^k+k-h, w=k+2-floor(log2 D), x=2h+5. The potential is

    P(h,k)=45(k+2)4^k+134w4^k+2x^2.

Every successful costed edge (h,u,c) satisfies c+P(h,k)<=P(u,l). Same-band even exits halve D, a band jump finances its entire predecessor sweep, and the odd drain is financed by the x^2 increase. At fatal height w=0. Strong induction on the remaining primitive transition count proves that every raw halt arrives at a reachable fatal reset with the global bound:

```lean
theorem blank_fatal_bound (n : Nat) (hh : HaltsAfter machine n) :
    ∃ H N, Reach 2 H ∧ Band H N ∧ Fatal H N ∧ n+2≤48*(N+6)*4^N
```

This is checked by Lean 4.36.0-rc2 with propext, Classical.choice, Quot.sound only, against the locally reconstructed exact relevant Frontier definitions, not an unrestricted new Cover. In particular no simulation extrapolation or claim of nonhalting is used. Next integrate the unmodified Frontier module and weighted interface; exclude the remaining late fatal tail to obtain a genuine Cover.


## 8. Two-sided score bound and conditional Cover

The complete original Frontier.lean (Git blob 115438c4f244b5416a91be4dd7a3f12103d5448d) was copied verbatim, blob hash matched, then rebuilt with the four preceding modules. [PrimitiveClockThreshold.lean](PrimitiveClockThreshold.lean) and [PrimitiveClockTwoSided.lean](PrimitiveClockTwoSided.lean) compile against that original source closure, only standard axioms. The former gives a conditional Cover (DecidedBelow B) for the actual one-hole D0 cylinder from LateFatalExcluded K and scoreEnvelope K<=B, including all 24 nonhalting ordinary D0 completions. It also checks the symbolic champion-stage threshold 2^a-1-(a+8)/2 for a>=3, without evaluating any towers. The latter proves exact finite reachability sufficiency and the lower bound:

```lean
theorem blank_fatal_two_sided (n : Nat) (hh : HaltsAfter machine n) :
    ∃ H N, Reach 2 H ∧ Band H N ∧ Fatal H N ∧
      16*4^N≤n+1 ∧ n+2≤scoreEnvelope N
```

Thus any genuinely reachable fatal index N with 16*4^N>B is an actual counterexample to the proposed upper score B, not a prepared-state simulation. This closes the converse source bridge. The conditional one-hole Cover has an explicit, still-unproved arithmetic reachability premise and is not an accepted closure of Raw10/H484. The actual weighted blank-delay adapter and final champion-score sandwich are now in [ChampionScoreWindow.md](ChampionScoreWindow.md).
