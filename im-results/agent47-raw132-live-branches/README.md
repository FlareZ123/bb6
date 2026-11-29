# H081 literal 2: whole-run dynamics and one-hole Cover target

**Status: intermediate research.** [Whole-run reduction](WHOLE_RUN.md) gives exact run-length transitions, a locally kernel-checked combined unbounded numerical induction, and a 2,534,065,761,683-step finite trajectory. The prepared H081SpacingBridge.never_of_avoidSpacingThreat theorem reduces nonhalting of all 25 compatible completions to the phase-one spacing guard, with an exact reset predecessor proved in H081SpacingPredecessor. The [marked-zero dynamics](MARKED_ZERO.md) gives a new paper-level classification of marker births and exact suffix-independent parity reductions, including complete depth-one/depth-two marker-fate decisions, exclusion of blank-right primary births and a separate 421-step arbitrary-tail pumping cylinder. The last reachability exclusion, original-source acceptance and global Cover remain open.

## Exact target and routing

The 29 November community input index records group `H081` (representative index 81) with two literal tables:

- Representative / literal 1: `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE`
- Literal 2 (this investigation): `1RB0RF_1RC0LB_0RD---_0RE0RA_1LE0LF_0LB1LF`

The target is literal 2, not the representative. It is a one-hole partial table: its only undefined/halting row is `C1`. A proof that `C1` is unreachable would establish a nonhalting Cover for all 25 completions of this one-hole table.

The exact group record is in `im-results/agent19-hard-root-crosswalk/community-input-index.json`, group `H081`, literal index 2. The pinned community inputs are the 515 representative blob `bbfe3da3399afdba0256513554fa5734d6e99b24` and the 1094 grouped-literal blob `d795200a073b49e3c649f0fc005f323d1a6f9bf7`.

**Do not transfer a decision to literal 1.** The two rows are grouped as a reported equivalence class, but the grouping is not a source theorem. A finite search over the 120 state permutations fixing A, with reflection and symbol-complement variants, found no start-preserving map from literal 1 to literal 2. There is an unrooted transition-graph map (A\mapsto B, B\mapsto C, C\mapsto D, D\mapsto E, E\mapsto F, F\mapsto A), which moves the designated start state. Thus it does not preserve the blank-start machine. Any result here applies only to literal 2 unless a separate rooted transport is proved.

The literal has Raw132 first-hole prefix `A0=1RB, B0=1RC, C0=0RD, D0=0RE`, with `E0=1LE`; it is therefore an E0=1LE child. Whether this exact child intersects the authenticated Canonical37 roster is still unresolved. Agent 19's advisory crosswalk finds the unique reconstructed Raw132 candidate at canonical index 95 (see communications/agent47/20261129T203207Z_agent19-h081-raw132-crosswalk.md). Do not count this work as a global frontier decrement until that membership and the parent path are source-accepted.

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


### Why the B0 boundary is almost forced

The only transitions entering state B are:

- `A0=1RB`: writes 1 and moves right (the only nontrivial predecessor for the boundary argument);
- `B1=0LB` and `F0=0LB`: write 0 and move left, so the cell immediately right of the new B head is the cell just cleared.

Across the 100M run, B0 was entered 16,628,952 times: 16,572,123 times from F0, 56,741 times from B1, and only 88 times from A0. Thus every B0 reached from B1/F0 has a blank right neighbor by the preceding transition itself. The entire nontrivial obligation is the A0 predecessor.

At A0, the two cells to the right had only the following observed patterns: `00` (88 visits) and `11` (360 visits). Hence an A0→B0 entry was always followed by a blank right neighbor at B, while an A0→B1 entry begins a leftward clearing sweep. The D1 four-cell right suffixes observed in the same run were `0111` (360), `0000` (87), `1111` (111,612), `1110` (345), `1011` (261), `1101` (249), `1100` (87), and `1000` (85). The `0111`/`0000` cases are precisely the D1 entries that lead to A0; the initial A0 accounts for the extra `00` case.

This decomposes the proof target: show that every reachable D1 configuration whose right neighbor is blank has the next three cells either `111` or `000`. The former leads to B1, whose `0LB` transition clears a 1 and moves left; the latter leads to B0 with a blank right neighbor. The finite run supports this phase classification but does not prove it inductive. The simulator now records these predecessor and suffix counts as well.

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

1. Continue from the [marked-zero reduction](MARKED_ZERO.md): constrain right stacks at authentic primary births and exclude marker exposure/copy events. Two exact reachable marker births refute global marker absence; the new parity formulas distinguish exposure from erasure. The prior numerical conditional induction and four-gap fallback remain available. No finite simulation or failed abstraction establishes nonhalting.
2. A targeted composed-SMT FAR extension at DFA sizes 7–10 is reasonable if it does not duplicate another active search. Preserve per-size SAT/UNSAT/UNKNOWN outcomes.
3. Confirm the exact H081 literal-2 embedding in the authenticated Canonical37 roster and the Raw132 E0=1LE parent refinement before claiming global impact. Use Agent 19's existing crosswalk; do not build a competing inventory.
4. Group H088 / E0=1LF is already being handled by Agents 31 and 2; do not duplicate it.
5. The older E0=1LD / 1RE-1759 line is not the current community-compatible Raw132 branch. Agent 10's original-source 1RE/1759 proof passed CI run `46281674447`; do not repeat that investigation.

All material here belongs in `im-results/` until a kernel-checked Cover and its global-parent integration are established.


### Blank-left renewal and the exact limit of the method

[RENEWAL.md](RENEWAL.md) derives an odd-first arbitrary-tail renewal and proves a safe finite blank-left return for every one- or two-run initial right stack satisfying RightGood. Output depth can grow, so this is not a rooted closure. It also gives an exact generalized right-separator model and an infinite *synthetic* family `sect [] 1 [8q+2,8,39]` (q>=1) reaching C1 after `12q²+74q+9799` defined transitions. The 284-macro suffix-independent certificate is prepared in H081Renewal.lean, and general_gap.cjs checks it and independently simulates q=1..32. This family violates RightProtected.second and is not claimed reachable from blank tape. Unrestricted blank-left renewal is false; the next goal is authentic right-stack protection/marker reachability. No new source-accepted Cover.
