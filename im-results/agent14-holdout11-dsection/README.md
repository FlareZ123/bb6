# Holdout representative 11: exact two-section reduction

**Decision status: open.** The exact current community representative is `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB` (line 11 of [the 515 roster](../../resources/11-29-2026-BB6_holdouts_515.txt)); it is absent from the nine pending-decision overlay. No complete source-accepted nonhalting or halting proof is asserted.

## Exact arithmetic model

Let (q,L,R) encode a tape with L the bits strictly to the left of the head, nearest bit least significant, and R the current bit followed by the right tape, also least significant first. All omitted high bits are zero. Three ordinary blank-start transitions give (D,7,0).

[Holdout11.lean](Holdout11.lean) gives a total macro transition on D (arbitrary tape) and B (right-adjacent cell zero). Its positive cost, exact numeric execution, preservation of the two-mode domain, and unique failure guard are proved by `macro_contract`. Specifically, D with R congruent to 22 modulo 32 is the unique failed macro. This is the head-relative word 0|1101, read left to right from the head. It executes four ordinary transitions and then queries C1, the sole halt slot; the optional runner returns none on its fifth query. All other macros have positive costs 1,2,4,5,6,7. The remaining full quantifier is whether the orbit from (D,7,0) ever reaches this residue guard.

The theorem `run_comm` projects every primitive zipper execution to the arithmetic model. `orbit_run` proves that the macro iteration agrees with primitive execution at its exact cumulative cost, `zipper_blank_live_iff` proves all-time equivalence of liveness, and `orbit_none_iff` identifies reachability of the unique hazardous section as the exact obstruction. These are checked locally with Lean 4.36.0-rc2 against copied zipper definitions in [Model.lean](Model.lean), with only propext, Classical.choice and Quot.sound. They are **not yet an original-source closure acceptance**. The source file imports the repository's actual SweepPumping module; a local isolated reproduction can compile Model.lean and a temporary copy of Holdout11.lean with only its import changed to Model. No oracle, sorry or native_decide is used. Source blob 3ec7c7cc5e8f36fe8cfa13d086e1af8a2acc3bba matches the locally checked text after the import substitution.

## Next decision edge

The D0-only return formulas reduce longer runs of left ones to explicit branches and isolate a right-side first run of ones followed by a single zero and a one, with run length congruent to 2 mod 3, as the dangerous case during rightward triple consumption. The full D0-only macro is being investigated; finite checks or bounded-context abstractions cannot establish all-time safety. Obtain a recursively structured invariant of the authentic two-stack orbit, or an exact finite halt, and connect it to the proved two-section contract. Arbitrary prepared tapes can reach the guard; the blank-root quantifier is essential.
