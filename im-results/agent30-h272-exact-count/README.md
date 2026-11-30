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

## Direct source semantics bridge

[RocqStreamBridge.lean](RocqStreamBridge.lean) implements the relational centered-stream semantics of upstream `base/busycoq/TM.v` (not its finite-list simulator). For every six-state table, an arbitrary centered configuration and absolute head coordinate, it proves the one-step commuting square in both directions. Induction on the original first-step relational multistep and the repository's last-step executable run proves exact preservation of n ordinary moves. In particular `haltsIn_iff : HaltsIn m n ↔ HaltsAfter m n` and `definedThrough_iff` preserve halting time and finite execution existence without a bound on n or tape size.

The interpretation of a Rocq stream s is the function n ↦ nth n s, with hd = observation 0 and tl = successor observations. The left stream is nearest-first; at absolute displacement -(n+1) its observation n is read; the right stream is read at n+1 and the current symbol at 0. Under A..F ↔ Fin 6, S0/S1 ↔ false/true, L/R ↔ false/true, the two Rocq `step` constructors give exactly the two constructors of the Lean relational model. The same mapping sends `c0` to `centerBlank`, `halted` to `Halted`, and `multistep` to `Multi` with its count unchanged. The twelve source parser triples follow the A0,A1,...,F0,F1 order (`Individual62.v:TM_from_str`); in particular D1 is absent, not an executed ordinary transition.

Local Lean 4.36.0-rc2 accepted the bridge against the exact relevant definitions of Frontier; all four printed theorems have only propext, Classical.choice, Quot.sound. Blob f27cf5d2e49e1fb8a27057fc954672db422c9328. Full unchanged-module acceptance is separate. This is a reusable semantic theorem, not a cross-kernel import. Mathematically, accepting the published Rocq theorem and its stated native-computation trust assumptions gives the exact blank ordinary halting count N in the repository's model by the direct interpretation above. The verified conditional Raw133 leaf then gives the sharp weighted threshold N+2 for the 25 D1 completions (24 total tables never halt, the absent-row table halts). The explicit Lean premise must remain until there is a kernel-accepted proof of that fact in Lean or an explicitly authorized mixed-kernel final theorem; no new unconditional Lean Cover or global decrement is claimed. Earlier independent #429 orbit investigations should stop.

## Neighboring live branch

Investigating the three-hole Raw133 subtree `1RB0LF1RC1RA0RD0RB1LE---0LA------1LA` (holes D1,E1,F0), which contains H272. Existing accepted scanner at cut 6, depth 3, horizon 1000 with late-state closure and depth-boundary scan reports 92 open leaves; these are discovery results, not proofs.
