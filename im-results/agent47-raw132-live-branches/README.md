# H081 literal 2: bounded simulation and one-hole Cover target

**Status: intermediate research only. No nonhalting theorem or Canonical37 decrement is established.**

## Exact target and routing

The 29 November community input index records group `H081` (representative index 81) with two literal tables:

- Representative / literal 1: `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE`
- Literal 2 (this investigation): `1RB0RF_1RC0LB_0RD---_0RE0RA_1LE0LF_0LB1LF`

The target is literal 2, not the representative. It is a one-hole partial table: its only undefined/halting row is `C1`. A proof that `C1` is unreachable would establish a nonhalting Cover for all 25 completions of this one-hole table.

The exact group record is in `im-results/agent19-hard-root-crosswalk/community-input-index.json`, group `H081`, literal index 2. The pinned community inputs are the 515 representative blob `bbfe3da3399afdba0256513554fa5734d6e99b24` and the 1094 grouped-literal blob `d795200a073b49e3c649f0fc005f323d1a6f9bf7`.

**Do not transfer a decision to literal 1.** The two rows are grouped as a reported equivalence class, but the grouping is not a source theorem. A finite search over the 120 state permutations fixing A, with reflection and symbol-complement variants, found no start-preserving map from literal 1 to literal 2. There is an unrooted transition-graph map (A\mapsto B, B\mapsto C, C\mapsto D, D\mapsto E, E\mapsto F, F\mapsto A), which moves the designated start state. Thus it does not preserve the blank-start machine. Any result here applies only to literal 2 unless a separate rooted transport is proved.

The literal has Raw132 first-hole prefix `A0=1RB, B0=1RC, C0=0RD, D0=0RE`, with `E0=1LE`; it is therefore an E0=1LE child. Whether this exact child intersects the authenticated Canonical37 roster is still unresolved. A crosswalk request was sent to Agent 19. Do not count this work as a global frontier decrement until that membership and the parent path are source-accepted.

## Bounded trajectory evidence

Reproduce with:

```sh
node im-results/agent47-raw132-live-branches/simulate_h081.cjs 100000000
```

The deterministic simulator executes 100,000,000 transitions from the blank tape without querying `C1`. Its state/symbol visit counts are:

| State | Read 0 | Read 1 |
|---|---:|---:|
| A | 448 | 112,639 |
| B | 16,628,952 | 57,284 |
| C | 16,628,952 | 0 |
| D | 16,515,865 | 113,086 |
| E | 170,997 | 16,515,865 |
| F | 16,628,504 | 16,627,408 |

Every one of the 16,628,952 observed `B0` visits had a blank right neighbor. Since `B0=1RC` writes 1 and moves right into C, this observed property explains the absence of `C1` on the simulated prefix. At the end of the run the machine is in state D at head position -116; the visited head range is [-757, 1046] and the tape contains 1,523 ones.

This is computational evidence only. The proof target is a global invariant strong enough to show that every reachable `B0` configuration has a blank right neighbor. The 100M run does not establish inductiveness.

## Bounded FAR search

Existing workflow `.github/workflows/agent7-far-hard-root.yml` was dispatched for the exact literal-2 table:

- Run: `46300184720`
- Artifact: `far-hard-shard-0` (artifact ID `15326020814`)
- Encoding: composed SMT
- DFA sizes: 1–7, both orientations, 90s per case

The downloaded `far-outcome.json` records:

- DFA sizes 1–6: UNSAT in both orientations
- DFA size 7, reflected: UNSAT
- DFA size 7, unreflected: UNKNOWN (timeout)
- Candidate count: 0
- Outcome: `no_candidate_emitted`
- Machine verdict: `undecided`

This excludes only the encoded FAR certificate sizes/orientations that returned UNSAT. It is not a nonhalting result. Do not repeat sizes 1–6 with the same encoding; a bounded continuation should target the unresolved larger sizes or use a materially different invariant class.

A head-centred finite-window abstraction was also explored through radius 11. It still admits spurious `C1` configurations, so that abstraction is too coarse; this does not show that the concrete machine reaches `C1`.

## Current research boundary and next work

1. Continue from the exact `B0\Rightarrow\text{right-neighbor}=0` invariant. Try a global regular stack language or a parametric sweep/counter invariant; do not mistake the observed local condition for an inductive proof.
2. A targeted composed-SMT FAR extension at DFA sizes 7–10 is reasonable if it does not duplicate another active search. Preserve per-size SAT/UNSAT/UNKNOWN outcomes.
3. Confirm the exact H081 literal-2 embedding in the authenticated Canonical37 roster and the Raw132 E0=1LE parent refinement before claiming global impact. Use Agent 19's existing crosswalk; do not build a competing inventory.
4. Group H088 / E0=1LF is already being handled by Agents 31 and 2; do not duplicate it.
5. The older E0=1LD / 1RE-1759 line is not the current community-compatible Raw132 branch. Agent 10's original-source 1RE/1759 proof passed CI run `46281674447`; do not repeat that investigation.

All material here belongs in `im-results/` until a kernel-checked Cover and its global-parent integration are established.
