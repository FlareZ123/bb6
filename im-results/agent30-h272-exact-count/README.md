# H272 / #429: exact-count ingestion into Raw133

## External theorem

Machine: `1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA`.

Pinned source: [Yeyito777/bbchallenge-discoveries @ 3b96086164e96262122e230006869938cc01b294](https://github.com/Yeyito777/bbchallenge-discoveries/tree/3b96086164e96262122e230006869938cc01b294/bb6-holdout/rocq/bb6-fast).

- `base/theories/Rules.v`: defines exact machine, blob 5b0b9d6488dd3afd335757410afd882a75269728.
- `base/theories/Statement.v`: defines n_steps, blob fffd7ebe739a36ef9d3b9d3edf7f43377cd99f60.
- `proof_x/XFinalProof.v`: closed theorem `bb6_holdout_steps : halts_in tm c0 n_steps`, blob 7c5b771a1b3bc8c6e4a69aacc6b38dad2b654c75.
- `run_out_x/rebuild.txt`: reports independent rebuild of 707 exact-count jobs, all passing, 709 identical .vo files, blob 9014689bfa7260c3dfe662c24d6dce6c14b02188.
- `run_out_x/XFinal.out`: assumptions report, blob bfcd4333981d3faecd848dd602652ce600130f90. Uses Rocq primitive integer/array semantics and native computation. No local Rocq rebuild performed here.

N = 6448902863343978619509980365051027907909194602118636181048891434378153619188133 is the ordinary step count (halt query excluded), N+1 the standard halting score, N+2 the exact maximal weighted score including the delay-one predecessor.

## New checked integration

`H272WeightedLeaf.lean` (blob 93912c1d2be2ed2d2ef6677340baf56a4ea3a551) compiles under Lean 4.36.0-rc2. Use accepted Canonical77 artifact 14997966221 (run 45554648116), original HardRootCore.lean, and rebuild original LateStateClosure, Agent46StateClosure, Agent46CanonicalCut, Raw133Base from accepted Raw133 artifact 15316015110 (run 46274832859) in that order against the same Canonical77 dependency directory. Do not mix incompatible precompiled common modules between artifacts. Then compile this file. All 12 printed declarations depend only on the usual propext, Quot.sound, Classical.choice (or no axioms).

The checked path, parent compatibility and exact delay set [0,1] are unconditional. Given explicit `h : HaltsAfter h272 ordinaryCount`, the new theorems prove D1 final query, exact sharp weighted threshold N+2, attainability by a blank-root six-state machine, and a bounded Raw133 Cut whose check succeeds for any B >= N+2. N+2 <= 2^262 is kernel-decided; the existing champion threshold 2^2600 is vastly larger.

The external Rocq theorem is genuine published evidence, not a Lean theorem supplied by this file. No cross-assistant proof translation or new global cover is claimed. Retain the premise until a sound integration exists; do not treat this file alone as discharging the machine. Earlier independent #429 orbit investigations should stop.

## Neighboring live branch

Investigating the three-hole Raw133 subtree `1RB0LF1RC1RA0RD0RB1LE---0LA------1LA` (holes D1,E1,F0), which contains H272. Existing accepted scanner at cut 6, depth 3, horizon 1000 with late-state closure and depth-boundary scan reports 92 open leaves; these are discovery results, not proofs.
