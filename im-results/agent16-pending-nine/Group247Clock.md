# Group 247: a primitive-clock upper envelope for the 25-level halting proof

Status: mathematical derivation from pinned source, pending independent review and Lean replay of the clock strengthening. No coverage row is yet removed on this basis.

Literal: `1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_---0LA`. Current community group 247 (#64). Source: google-deepmind/cryptids commit `745c4e27153c4f748f3304625e65228bec127145`, BusyBeaver/BB6/Halt/M_1RB0RB_0LC1RA_1RD1LC_1LA1LE_1LF0LD_HHH0LA.lean, blob `dceccfcc00bf039d5c4f21750b71a0748e8de721`. The source concludes is_halt; the additional goal here is an upper bound on the standard primitive-step score.

Define T(0)=2, T(h+1)=2^T(h). I derive a strict score upper bound T(54), vastly below the repository's attained champion. No astronomical integers need be expanded.

## 1. Lift sweeps to primitive steps

In the pinned source, sim_init reaches recCfg U0, U0=[b,b,a,a], in exactly 31 primitive steps (symRun's explicit count). The function sweep is a transducer on finite words of L2 letters. Its proof sim is based on the fixed RunWin cell rules. Their successful transition counts are:

| rule | count |
|---|---:|
| B_start | 6 |
| D_a, D_ab, D_bb | 2, 11, 6 |
| C_a, C_b | 2, 4 |
| D_grow, D_halt | 3, 2 |
| C_edge | 6 |
| A_a, A_b, A_c | 2, 2, 6 |
| A_end, A_end0 | 1, 1 |

D_halt then queries the undefined F0 row; the final halt query is counted once, separately. The transition proofs use symRun_open_star_of_eq, symRun_blankL_star_of_eq, etc.; their explicit length is preserved by symRun_multiStep in RunWin. No inferred timing from existential reachability is required.

For dscan s w v define potential P=|w|+|v|+[s=t1]+1. A dturn(w',v') output has |w'|+|v'|≤P, a dovf(v') output has |v'|+1≤P, and a dhalt output is assigned size 0. Induct on w: t0/a and t2/a remove one letter and add one; t0/b removes one and adds the pending t1 flag; t1/b removes one and the flag and adds two; t2/b removes one and adds one. The t1/a terminal has |w'|=2+|tail|, so the bound holds; t0/empty adds one, t2/empty has size |v|+1. The t1/empty halt is immediate after its two successful steps. Each recursive edge uses at most 11 successful primitive steps and every base case at most 3, so dscan costs ≤11(|w|+1).

A sweep starts at u=b::w with v=[b,c]. Thus P=|u|+2. In the dturn case apass consumes one P3 per step (at most 6 primitive moves per letter) and ends with one A_end step; the output length is |w'|+|v'|. In the dovf case C_edge costs 6 and oscan consumes each P3 at at most 6 primitive moves, adds one letter to its accumulator [a], and terminates with A_end0 (one move). A successful overflow output has size |v'|+1. Hence every nonstuck next sweep increases word length by at most 2. Both next and halt sweeps have successful-move cost ≤32(|u|+4), since even the overflow branch costs at most 6+11|u|+6+6(|u|+2)+1. The dturn and halt cases are cheaper.

If runSim n U0=.halt then ≤n sweeps execute, all previous sweeps are next, and input length at sweep i (zero-based) is ≤4+2i. Total standard step score ≤32+32*n*(n+7) by summing and including the initial 31 moves and the final halt query. This also avoids any reliance on the runtime of the Lean proof evaluator.

## 2. Lift the 25 tower levels to a bounded sweep count

The source proves run_A6 and run_B518 with 36 and 519 sweeps, giving a 555-sweep prefix. reach2_init performs level 1 at q=42, J=1. kform gives 3K+2=14*4^43, the level costs K+1 sweeps, and the next parameter q2=floor(K/12)-1, variables empty. Both cumulative sweep count and q2 are <2^128<T(4). This uses the actual recurrence from level_end and runSim_add.

For each remaining level j=2..25, let q, vars, n be the actual current parameter, variable list, and cumulative sweep count. The source tower_step and tower_halt use J=evalTerms vars levjJ, K=TT q J+R11_H q, and kform (q≥1000) gives 3K+2=(3J+11)*4^(q+1). The level adds K+1 sweeps. A nonterminal level updates q'=floor(K/12)-1 and vars'=(q-dq)::zipWith (v+a-b) vars shiftsj (Nat subtraction), as seen in the constructive witnesses in tower_step.

The exact coefficient list weights sum c*(1+k) for each term (c, const k) or (c, varPlus i k). The 24 values for j=2..25 are:
4582,4990,5950,1722,6854,7486,2136,22,1150,9966,10166,2656,11574,22,410,14,13214,3514,13822,14302,3746,3888,16150,16262.
The maximum shift increment a is 3, across all 23 shift lists. The companion parser checks these facts against the exact upstream blob.

Suppose q,n and every variable are ≤X=T(h) for h≥4. getAt outside the list is zero. Each term evaluates to ≤c*(1+k)*(X+1); consequently J≤16262*(X+1)≤X² since X≥65536. As q≤X,
K ≤ (3X²+11)*4^(X+1) ≤ 4X²*4^(X+1) ≤ 2^(4X+4).
Therefore n+K+1 ≤ 2^(4X+5) ≤ 2^(8X) ≤ 2^(2^X)=T(h+2), using X≥65536, X≤2^X, and 8X≤2^X. Also q'≤K and each new variable ≤X+3≤T(h+2). These inequalities apply even if a list index is out of range; no residue-derived lower bound has been used as an upper bound.

The source proof starts with actual witnesses at level 2 and its constructive step proof yields the next witnesses; attaching the cumulative sweep count uses runSim_add at each step. Apply the invariant through levels 2..25 (23 steps and a terminal halt), starting h=4, to obtain a halting sweep count n≤T(52). This is a proof-level induction on the 24 source certificate applications, not a numerical evaluation of their tower values.

## 3. Clock and comparison

For X=T(52)≥65536, 32+32X(X+7)<2^(2^X)=T(54). By sections 1–2 the standard primitive score is <T(54), hence also weighted score with any of the repository's bounded blank-prefix surcharges (the gap exceeds any such small constant). A formal connection to the repository's weighted score convention and canonical frontier row remains to be implemented.

For the current champion, use the repository's sectionResult recurrence: right parameter starts at 63, and each section increment maps b↦2^b−1. The initial section runs seven increments, with exponent initially 6 and increasing. The second section length resetIndex 3 f.exponent = 31*2^f.exponent−1 ≥1983, and its starting right parameter is at least 63. For b≥T(h)+1, 2^b−1≥T(h+1)+1. Each increment's successful cost is ≥2^b (existing increment_ge_pow lemma). Thus at least the first 100 increments of the second section alone imply a champion score ≥T(100). In fact much less is enough. See CostRecurrence.lean, ChampionScoreLowerBound.lean and ChampionScoreLargeThreshold.lean; verify the exact current attained-score equality before converting this to a local cover certificate.

The new comparison reduces the source-clock obligation for this huge halting root to small induction lemmas and a finite, exact source-linked certificate. Neither a fresh simulation nor the integer value of the score is necessary.

## Coordination

Group 170 is already r3 in the six-root proof at upstream 3647718b and local run 45178351479, not a newly solved root. The redundant Pending170 source audit 46287174427 was cancelled after discovering that crosswalk. Do not count it again.
