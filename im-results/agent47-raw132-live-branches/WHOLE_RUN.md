# H081 literal 2: whole-run return dynamics

**Status:** locally kernel-checked numerical reduction to a single spacing guard. It suffices to exclude `SpacingThreat` (phase one, leading 1, and an occurrence of 2 among the next four digits or next four equal `1110`) on the authentic orbit, equivalently to exclude its reset predecessor `ResetSpacingThreat`. The [marked-zero reduction](MARKED_ZERO.md) now classifies all primary births, excludes blank-right birth predecessors, and gives a complete exact marker-fate decision for depth-one/depth-two residual right stacks and a 421-step pumping cylinder (paper proof, not yet Lean-checked). The raw-machine adapter is prepared; full original-source closure and the last reachability exclusion remain open. No Cover or Canonical37 decrement is claimed.

## Exact target

H081 literal 2 is `1RB0RF_1RC0LB_0RD---_0RE0RA_1LE0LF_0LB1LF`. Only C1 is unassigned. A nonhalting proof for the partial computation covers all 25 completions. Do not transport to H081 literal 1 by its unrooted state permutation. See Agent 19's advisory crosswalk in communications/agent47/20261129T203207Z_agent19-h081-raw132-crosswalk.md for the unique reconstructed Raw132 candidate; authenticated Canonical37 membership is separate.

## Run-length section

At B scanning zero, let the left tape (nearest first) be encoded as nonnegative digits a,b,... by concatenating runs of that many ones followed by a zero, with infinite trailing zero digits. Encode the right tape by g leading zeros followed by positive one-run lengths n,m,... separated by exactly one zero. Use g=0 and empty run list for an entirely blank right half. Start at primitive time 1 with left [1], right blank.

In the table below, L denotes the remaining left digits, R the remaining right runs. A superscript on a digit denotes repetition of that digit, not a raw tape-bit run. If a resulting right list is empty set g=0. In the reset row, n=0 represents the previously blank right half, in which case R is empty and the run n+3 is newly created.

| Input section | New left digits | New right runs; phase | Primitive cost |
|---|---|---|---:|
| (a,L); g=2, n,R | (a+n,L) | R; g=3 | 5n |
| (a,L); g=1, n=2k+2,R | (0,0,1^k,a+1,L) | R; g=1 | 6k+5 |
| (a,L); g=1, n=2k+1,m,R, m>=1 | (m-1,1^k,a+1,L) | R; g=3 | 6k+6+5(m-1) |
| (a,L); g=1, n=2k+1, no further runs | (1,0,1^k,a+1,L) | blank | 6k+4 |
| (a,b,L); g=3 or blank, n,R | L | prepend a if positive to (n+3,R); g=b+1+[a=0] | 8+a+b |

The inner odd rule also works at m=1, where the five-step transfer has length zero. The simulator conservatively stops for m=1 or g>3. These are grammar-exit conditions, not halting events. In fact g=4 can be handled by the same reset bit equation, creating a new run of length 3 separated by one zero from the previous right runs.

### Derivation and Lean

H081Macro.lean imports the repository's SweepPumping interface and proves:
- five-step transfer 001 to 00, extending the left run;
- six-step transfer 0111 to 01, prepending left bits 01;
- explicit terminating cases for even and odd runs;
- their arbitrary-length compositions via join0;
- reset: seven primitive steps write three ones on the right and enter F on the left; F transfers a ones, then F0 enters B, which clears b ones. This proves exactly 8+a+b transitions.

The file compiled locally in Lean 4.36.0-rc2 against a minimal copy of the exact Move, PartialMachine, Z0, move0, step0, run0, run0_add and join0 definitions. The original repository dependency closure has not yet been compiled locally. Explicit-list equations quantify over arbitrary untouched tails. A complete bridge for implicit trailing zero padding and an inductive proof of the reachable grammar are still needed; the local preflight is not a source-accepted nonhalting theorem.

### Reproducible finite experiment

From this directory:

    python check_h081_macro.py
    g++ -O3 -std=c++17 h081_macro.cpp -o h081_macro
    ./h081_macro 100000000

The independent Python cell-level simulator agrees with every full left/right tape reconstruction and step count for the first 10,000 whole-run returns (2,754,077 primitive transitions). The C++ run completed 100,000,000 macro steps, representing 2,534,065,761,683 primitive steps from blank; observed maximum right-run count 6, left digit length 27,211, compressed left run count 18, reset second digit 2, leading left digit 44,219. Neither grammar-exit condition occurred. These are finite computational observations, not an infinite safety proof.

## Next mathematical reduction

For a reset phase with leading left digits (a,1,c,L), a>0, combine reset with the next g=2 transfer. This yields (a+c,L), retains phase 3, adds 3 to the first right run (or creates 3 from blank), and costs 9+6a. In particular through t pairs of ones, the leading digit grows by t, the right run grows by 3t, and the primitive cost is t(9+6a)+3t(t-1). This permits a second acceleration over long strings of digit 1, which dominate the orbit. Exceptional zeros and twos become the actual symbolic state variables. Seek an inductive language on those defects rather than more raw simulation.

The main safety issue is a reset output with a large gap that creates multiple internal right zeros. With g<=4 and arbitrary positive right-run lengths the gap grammar is closed on the right provided the new reset gap is <=4. A proof of a suitable bound on the exposed left digit remains outstanding. Existing finite-radius, capped-value pushdown and finite k-gram abstractions admitted spurious exits; do not repeat them unchanged.


## Stronger local theorem: one forbidden reset prefix

The exact source modules now form a pipeline:

- H081Macro.lean: bit-level transitions and arbitrary sweeps.
- H081Padding.lean: exact trailing-zero equivalence, numeric digit encoding, all section transitions.
- H081Section.lean: executable wholeStep, positive-time soundness, RightGood (all internal right runs >=3, bottom divisible by 3), quadratic paired-reset theorem and generic unbounded-run closure.
- H081Gap.lean: totality of wholeStep for RightGood and canonical gap 0..3; exact fourth-gap extension (when g=4, insert new right run 3 instead of boosting the first run). The four-gap system is defined on positive right stacks; its sole additional safety condition is a=0 implies b<=2, a>0 implies b<=3 at resets.
- H081Small.lean: **unbounded_avoid201** reduces all original three-gap safety obligations to one short forbidden prefix at reset states.
- H081Conditional.lean: **never_of_avoid201** and **never_of_four** transfer the corresponding sufficient conditions to NeverHalts for every compatible total machine.

The three-gap reduction maintains RightGood, GapGood, all nonleading left digits <=2, no left zero immediately followed by a digit >=2 (No02), and the phase-one properties a<=1 and n=2 implies a=0. Reset with a>0,b=0 produces phase 1; No02 implies the newly exposed a<=1, and the sole problematic output n=2,a=1 is exactly the reset input (2,0,1,...). The even sweep can create a new zero followed by 2 only when n=2,a=1; this is excluded. Odd-end runs have n>=3 by bottom divisibility. Odd-inner runs have m>=3, so their new leading m-1 is positive; all other inserted digits are 1 or a+1<=2. All cases, including implicit zero tails, are formalized.

**Earlier sufficient goal:** exclude `11101` at resets. The subsequent inductions below reduce this to a more structured phase-one spacing guard. The four-gap alternative remains available.

## Unbounded zero-defect language and first-occurrence theorem

The earlier `H081Predecessor.lean` and `H081Interior.lean` isolate the two reset predecessors `11101` and `21001` of a phase-two sum creating `201`, and the phase-one input prefix `101` which can introduce interior `201`. The new modules close the latter two routes.

- `H081Language.lean`: `LanguageClean` consists of (i) no adjacent zero digits in the left tail except in an all-zero suffix, (ii) no occurrence of `0101` anywhere on the left, (iii) phase one excludes prefix `101` and, when its right head is 2, the **whole** left word has property (i). `language_initial` and `language_step` establish these conditions for the initial section and **every** defined wholeStep from a RightGood input; no assumption of avoiding `201` or `11101` is used.
- `H081First201.lean`: `First201Clean` adds absence of every occurrence of `201` and absence of TwoThreat. `lang_resetThreat` excludes the `21001` branch by the tail double-zero theorem. `lang_no201_step` proves that no new `201` can arise from phase one under LanguageClean, from reset, or from phase two without TwoThreat. Consequently `first201_step` preserves First201Clean provided the current input is RightGood and is not a reset with prefix `11101`. This is a first-occurrence proof over arbitrary unbounded stacks, not a finite prefix search.
- `H081First201Bridge.lean`: the prepared original-source adapter `never_of_avoid11101` invokes the existing `never_of_avoid201` with the strengthened invariant. Given the auxiliary invariant and its exclusion of Reset11101, it yields NeverHalts for every compatible completion.

**Proof idea.** Reset only deletes digits; a phase-two transfer changes only the leading digit to a positive sum. An even phase-one sweep emits `00 1^k (a+1) L`. The tail condition survives because the new second zero is followed by a positive digit. If k>0, the positive prefix has at least two digits and cannot create `0101`. If k=0, the consumed right run is exactly 2, so the additional phase-one condition rules out the necessary input `001`. A right run of length 2 cannot follow an even sweep because every deeper RightGood run is at least 3. An odd sweep with no further run has k≥1 by bottom divisibility, and an odd-inner sweep emits a positive leading digit. Finally a phase-one reset with b=0 cannot expose `101`, because the previous left word would contain `0101`. These observations close the language under all branches, including implicit zero padding. The exact remaining bad predecessor `11101` gives `201` after a reset and phase-two transfer; it is the next genuinely missing reachability condition.

**Local evidence:** Lean 4.36.0-rc2 checked both new numerical modules using a minimal exact copy of Section, wholeStep, sweep1, resetOut, mkGap, RightGood, Has201, Prefix201, TwoThreat, ResetThreat and the unchanged twoThreat_predecessor proof. Public axioms: language_initial [propext, Quot.sound]; language_step and first201_step [propext, Classical.choice, Quot.sound]; lang_resetThreat and lang_no201_step [propext, Quot.sound]; first201_no_prefix [propext]. No sorryAx or native computation. The checked source modules were committed unchanged (commits 6de4f52f and 239313a7); the adapter is prepared, not yet original-source checked. Compile the existing source closure on H081First201Bridge.lean when an authorized manual dispatch is available.

Local Lean 4.36.0-rc2 kernel preflight passed all numerical and conditional lemmas with axioms restricted to propext, Classical.choice, Quot.sound. The later raw-semantics bridge preflight used copies of the relevant Frontier, SparseZipper and SweepPumping definitions and proofs, plus the standard run_append induction. The repository modules import the original source files; **fresh original-module source closure has not been run**. Manual CI dispatch is not available in this connector session. Run the existing shared source-closure workflow on H081Conditional.lean (audit theorem suffixes or explicit theorem targets according to the workflow) when available, without redoing discovery.

Failed approaches this incarnation: finite-radius head windows; capped-value finite pushdown abstractions; whole-run PDS with right bottom modulus and gap 3/4; finite k-gram closure and compressed defect k-grams. All either reached spurious abstract exits or grew prohibitively. They are not machine verdicts. A materially different proof of the small prefix exclusion is the best continuation.

## Strongest current reduction: phase-one spacing guard

All new proofs quantify over unbounded lists. Let g be the phase, a,b the first two left digits, n,m the first two right runs. The following proof chain is now complete at the numerical level:

1. [H081ShortBlocks.lean](H081ShortBlocks.lean), commit 04e5a8d6ec2bb859d288b7e523c99db55041ef79. `ShortClean` maintains the phase-one zero pair (a=0 implies b=0), forbids the short marked blocks `0 1^k 0 1` for k=3,4 except the transient blank-right case with two leading zeros, forbids corresponding interior marked-2 blocks, and excludes the reset prefixes 1101 and 11101. `short_clean_step` is conditional only on LanguageClean, RightGood, and absence of BadContinuation: g=1, n=6 or 8, a further right run, and left prefix 001. The blank-right exception is removed immediately at the following reset; odd terminal sweep lengths are constrained by bottom divisibility by three. `short_no11101` extracts the old outstanding guard.
2. [H081RightProtection.lean](H081RightProtection.lean), commit 05325f16b61c51f05fcdfe769da6254ad28134d8. `RightProtected` allows nonbottom 6/8 only in the first two positions, with a protected second run immediately consumed by phase two or an odd sweep. If phase one has a nonbottom top 6/8 then the whole left stack satisfies No00. This excludes BadContinuation. The step proof requires only LanguageClean and absence of DangerousReset: g=3, n=3 or 5, a further right run, a>0, b≠1, and (b≠0 or a even). At reset, a run n+3 can be 6 or 8 only when n=3 or 5; the excluded reset is precisely the potentially unprotected case.
3. [H081SmallOdd.lean](H081SmallOdd.lean), commit c3a2c97ce8bbdd6cf5bab7c8efbdce9ae45b07b3. `LowRight` tracks nonbottom 3 and 5 and the special reset behavior of top 2. No nonbottom 3 occurs below top; a nonbottom 5 may be second only at g=1 or 2. Phase-two exposure of 5 carries the exact SafePair guard. At g=3, top 2 requires b≠2 and if b=1 the next transfer's pair is safe. At g=3, nonbottom top 3/5 requires SafePair(a,b), where SafePair is a=0, b=1, or b=0 with a odd. `lowright_step` proves closure using `Spacing2` (after each nonleading 2, the next four digits contain no 2 and are not 1110), First201Clean, the tail bound ≤2, NoReset01 and RightGood. `no_reset01_step` establishes that the reset prefix 01 cannot arise from any First201Clean source. `spacing_step` preserves Spacing2 if SpacingThreat is absent. Only a phase-one increment of leading 1 creates a new nonleading 2, so all spacing failures have this one possible origin.
4. [H081SpacingClean.lean](H081SpacingClean.lean), commit 2a956a2b61d559821a21b0a0ea9408d738be8463. `SpacingClean` combines ShortClean, RightProtected, LowRight, Spacing2 and NoReset01. `spacing_clean_initial` and `spacing_clean_step` prove the base and complete combined numeric step under RightGood, the left tail bound ≤2, First201Clean, and ¬SpacingThreat. This eliminates circular assumptions: all next-state invariants follow from current-state invariants, and ShortClean excludes the guard needed for First201Clean. [H081SpacingBridge.lean](H081SpacingBridge.lean), commit 773286a65579b1eeee5ddee32c517c91de4a1180, prepares the original-machine adapter `never_of_avoidSpacingThreat`, invoking the earlier conditional theorem with the combined invariant.
5. [H081SpacingPredecessor.lean](H081SpacingPredecessor.lean), commit b8fc7f871e62066b1778a7d441cfd177e00f0115. `spacingThreat_predecessor` proves a first bad phase-one spacing state must come from a reset with a>0, b=0, third digit 1, and the four subsequent digits violating AfterTwo. Phase-one sweeps, including even continuation, and phase-two transfers cannot introduce SpacingThreat. The initial section is not threatened. Thus it suffices to prove absence of ResetSpacingThreat at every authentic reset.

**Next actual mathematical goal:** use the [marked-zero dynamics](MARKED_ZERO.md) to constrain the right stack at each authentic primary birth and prove the corresponding marked-prefix paths never expose a bad marker (including the copy cases). The naive invariant forbidding every bad marker is false: macro inputs 44 and 135 generate markers which are erased. The scalar descending recursion now resolves every depth-one/depth-two marked stack; a first odd residual head m=3 mod 4 forces exposure. The fixed scalar state [6,24,6] is a separate exact 421-transition pumping cylinder, with blank-root reachability open. The blank-right primary birth predecessors are excluded using existing language invariants. This is an unbounded paper reduction, not a source-accepted theorem. Avoid repeating the earlier coarse window searches and finite trajectory scans.

**Local verification:** Lean 4.36.0-rc2 accepted H081Language, H081First201, H081ShortBlocks, H081RightProtection, H081SmallOdd, H081SpacingClean and H081SpacingPredecessor, against exact copied numeric definitions and the prior predecessor proof. The public theorem axiom checks contain only subsets of propext, Classical.choice and Quot.sound. The repository blobs match the locally compiled files; source bridges H081First201Bridge and H081SpacingBridge are prepared but not yet checked against original full dependency closure. Use shared source-closure CI with H081SpacingBridge and H081SpacingPredecessor as roots when manual workflow dispatch is available. No unconditional nonhalting result, no machine verdict, and no global decrement is claimed.

### Final interface and explicit pattern classification

Commit 596e6c61a4d47b3c14b0552622fb48882a813835 extends H081SpacingBridge with `never_of_avoidResetSpacingThreat`: given the auxiliary invariant excluding the exact reset predecessor, the phase-one guard follows by induction using spacingThreat_predecessor and spacingThreat_initial. Prepared adapter; original-source closure still outstanding.

[H081SpacingPatterns.lean](H081SpacingPatterns.lean), commit 82565a006474b4112d69f994254cf2e8ef0c3e93, proves `spacingThreat_patterns`: under LanguageClean and SmallInvariant's tail bounds/No02 consequences, the only bad phase-one left prefixes are 12, 112, 1112, 11112, 11012, 11110 (implicit zeros count). This is an exhaustive arithmetic classification, not a proof of exclusion. Thus at the reset predecessor one need only exclude positive a followed by 0 and one of those six prefixes. The 11110 case may be terminal; ShortClean phase4 excludes 111101, but a terminal zero suffix still requires reasoning. This gives the next proof a small explicit target. Local Lean passed the classification with standard axioms only.

Final adapter commit 1d17966eafd75a206714415de580576d8bf99ce4 adds `never_of_avoidSpacingPatterns`, consuming the six-prefix classification with the exact No02-tail hypotheses already in SmallInvariant. It is the direct interface for a future auxiliary-invariant proof. The two previous adapter compositions also passed a local generic-premise type-check with the exact SmallInvariant projection shape; this is not full original-source acceptance.
