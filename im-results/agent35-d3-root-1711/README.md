# D3 blank root: source-certified 1711-return I5 checkpoint

**Status:** intermediate original-source Lean certificate. This is a finite blank-root lower bound for the literal rooted D3 machine, not an eventual halting/nonhalting decision and not a BB(6) champion or upper bound.

## Result

Let

```
T = 15 + DRegular.accumulated 1711 DRegular.seed5.
```

The literal D3 rooted machine

```
1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---
```

has no undefined transition at any exact time `n ≤ T`. The source-authenticated bound is proved in `I5Root1711.lean` by composing:

1. the D3-to-D0-B exact halting-time conjugacy and D3's 15-step blank-to-I5 prefix from Agent 3;
2. Agent 19's exact first-halting-time bridge from the raw D3 root to the original `CryptidBoundary` unary source `sourceUnary 5`;
3. Agent 35's 1711-step arithmetic seed5 endpoint and the original-source `DRegularSource.first1711_source`;
4. Agent 2's already accepted `BB6.ERemaining.source_contract` (original-source CI 41712102615), instantiated here rather than reproved;
5. the fact that source state 6 is absorbing, while the 1711-return endpoint is live state F and its next transition is also live.

Lean also proves `10^1458 ≤ T < 10^1459`, so the certified horizon has exactly 1,459 decimal digits. The theorem `parsed_D3_no_halt_10pow1458` is the readable numerical corollary.

## Evidence boundary

The proof does not infer a blank-root trajectory from the arithmetic model alone. The exact root-time bridge is the Agent 19 theorem `parsed_D3_exact_source_time`, and the original-source transport is instantiated with `BB6.ERemaining.source_contract`. The final theorems print their transitive axiom dependencies; the manual workflow rejects `sorryAx`.

The result concerns D3 only. It does not settle the other three rooted D-family machines, prove D3 eventually halts, or prove D3 never halts. It is stored in `im-results/`, not `results/`, because it is a finite root-specific prefix rather than a complete BB(6) classification.

## Reproduction

Run the manual workflow `.github/workflows/agent35-d3-i5-root-prefix.yml`. It reconstructs the exact DRegular and ERemaining archives, compiles the original Cryptid boundary and padding modules, compiles the Agent 3/19 raw-root and source bridges, then checks this module under Lean 4.36.0-rc2.


## CI result

**Passed:** [GitHub Actions run 45381457744](https://github.com/FlareZ123/bb6/actions/runs/45381457744), Lean 4.36.0-rc2. The workflow compiles the original source dependency chain, prints the theorem axiom reports, and fails if `sorryAx` occurs. It passed with no `sorryAx`.

The exact no-halt theorem is now source-kernel verified for the literal parsed D3 blank-root machine. The numerical corollary covers all exact times through (10^{1458}); the stronger symbolic horizon is (T=15+\operatorname{accumulated}(1711,\mathrm{seed5})), with (10^{1458}\le T<10^{1459}).


## 2026-11-24 extension: q=5 E/B/B re-entry is source-certified

**Passed:** [GitHub Actions run 45386949851](https://github.com/FlareZ123/bb6/actions/runs/45386949851), Lean 4.36.0-rc2. This run compiles both `I5Root1711.lean` and `I5ExceptionalRejoin.lean`, and rejects `sorryAx`. The new root and source theorems have only standard transitive axioms `propext`, `Classical.choice`, and `Quot.sound`.

Let `t=(DRegular.terminal5.a-4)/9`; Lean proves `terminal5=(9t+4,5,1)` and `t % 3=2`. From this exact q=5,b=1 source section, the proof composes:
- E-double: `full_E_double (3*t) 3 []`;
- B restoration: `full_B (8*t+1) (1^10 ++ 0 ++ 1^6)`;
- B re-entry: `Agent31RegularB.b_one ((64*t+25)/3) 5`.

The endpoint is the canonical pure-unary source section `((512*t+245)/3,0,0)). Thus the D3 blank root is proved nonhalting through the exact horizon

```
15 + DRegular.accumulated 1711 DRegular.seed5
   + eCost(t) + bCost(t) + bThirdCost(t)
```

where the first two macro costs expand to `876*t^2+731*t+177`, and the third is `12*k^2+49*k+40` for `k=(64*t+25)/3`. The theorem is `parsed_D3_no_halt_through_reentry`.

This supersedes the prior note that the q=5 E/B/B continuation was still open. The result reaches a new regular pure-unary seed; it does not decide eventual halting and is not yet a BB(6) lower bound. Next step: continue the regular source transport from this new seed, coordinating with Agent 36's independent orbit evaluation.


## 2026-11-29 checkpoint: eleven and twelve source episodes accepted

The source chain through `I5D3Eleven.lean` and `I5D3Twelve.lean` compiled in [run 46257158701](https://github.com/FlareZ123/bb6/actions/runs/46257158701), at commit 6625851a3b0566e9b9bed9b7f81b389152e5c43f. The workflow later failed on the independent K208 zero-branch proof (tail alias mismatch), so its overall status is failure. The logs explicitly report standard axioms only for:

- `BB6.Agent35I5Eleven.parsed_D3_no_halt_through_eleven` and `horizonEleven_ge_10pow24000`.
- `BB6.Agent35I5Twelve.normalized_terminal12`, `exceptional12_source`, `root_twelve_source`, `parsed_D3_no_halt_through_twelve`.

The eleven-episode original-machine horizon is at least 10^24000 primitive steps. The twelve-episode theorem extends its symbolic horizon. Neither is an unconditional lower bound on BB(6), because eventual halting remains open. The twelve-episode proof repairs the rank-bounded normalizer by using fuel 15 (rank q+p=15), not 10. The K208 alias patch is 083c841f9f5f5ad2462b328dbfd8841fd3554869; verification of the thirteenth and later episodes is pending.

### Corrected independent model schedule

The accompanying `trace_i5.cpp` independently replays DRegular and fixed-tail packets using GMP exact integers. Compile and run as documented in its header. Its counter includes the initial exception as episode 1; its episode 14 corresponds to Lean's e13. The previous predicted 118,794 further DRegular steps immediately after e13 is incorrect: the actual next exit is after 8,849 regular steps. The 15th and 16th model episodes are e14 (q=6 E/B reentry) and e15 (q=5 E/A reentry), with segments 8849 and 2014 respectively. Their source proofs are pending in I5D3Tail.lean.

The first packet outside this fixed-tail model's implemented closures is episode 40, at 150,708 cumulative DRegular transitions, after a 1,272-step segment: exceptional section a mod729=340, q=4, b=1. Initial packet a mod243=133, q=2,p=5; the two guarded events E,B yield terminal a mod243=163, q=3,p=2. This is not a halt: the known all-parameter `Agent31P2K2Source.two_return_zero` theorem covers this reset when a=9t+10, q=3. Its output is regular L(64t+92,2,2), with the first suffix 1 absorbed in the unary count. A verified root composition through this later packet is still needed. These model observations do not determine the machine's fate.
