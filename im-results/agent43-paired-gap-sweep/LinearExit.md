# Exact linear exits, opaque suffixes and separator-rank reentry

**Status.** The linear grammar and one-separator carry are kernel-checked against the original literal runner in [CI 47319819861](https://github.com/FlareZ123/bb6/actions/runs/47319819861), pinned to `f710e510c2d84eda75132ca70c1d16eff9ddc052`. The two new modules below compile under Lean 4.36.0-rc2 with exact relevant definitions/proofs copied from that source into a reduced local dependency harness. Original-source closure audit has been dispatched, but is not yet a receipt. No new blank-root decision or weighted Cover is claimed.

The target is the Raw10 pilot H262/H171 and H260/H465/H280, with H289 treated as a downstream companion according to the 15:06 Critic routing. The outstanding quantified obligation is `ResetClosed` in [ResetReduction.lean](ResetReduction.lean); arbitrary-length return proofs must be composed on authentic section configurations before consuming any literal.

## Exact right exits, including opaque suffix

Notation and literal semantics: [BoundaryCarry.md](BoundaryCarry.md). Write X=01, J=10101, K=01011 (nearest-first). For right exits from B on the entire regular language (X|J)*(epsilon|101), the exact output is obtained recursively:
- epsilon -> X, cost 3;
- terminal 101 -> K, cost 19;
- Xw -> X u, cost n+4, if w -> u cost n;
- Jw -> K u, cost n+20, if w -> u cost n.

All returns have state C. For Xw, B0 and C1 move left and leave the right continuation 01. The inner exit on w returns C with u; C0,A1 then prepend X to u. For Jw, the five left moves B1,D0,E1,F0,C1 leave the right continuation 00110. After the inner C return, the five right exits on that continuation cost 1,1,3,3,7 and prepend K to u, independently of u. This proves the formulas by grammar induction, not finite-word extrapolation. For example B on X^a 1 X^b, b>=1, returns C with X^(a+2)1X^(b-1) at cost 4(a+b)+15. C on 1w returns A with 1u at cost n+2. The prior terminal-separator theorem applies when b=0.

**New: [PairedGapProtected.lean](PairedGapProtected.lean).** Replace the terminal bases by 00W and 10100W for *any* opaque suffix W. Their exact outputs are XW and KW, with costs 3 and 19; the same X and J induction composes over arbitrary many separators. Every transition is a primitive-run equality uniformly in the untouched opposite tail and the arbitrary W, not an observational equivalence. Additional exact local rules B(11W) -> B(10W) in 3 steps and B(100W) -> A(101W) for RA / B(101W) for RD in 5 steps supply the essential zero-defect repair boundaries. No corresponding LB rule is assumed.

## New three-state parser and exact reentry rank

[PairedGapReentry.lean](PairedGapReentry.lean) treats an output tape O in (X|K)* as a *whole* token word. Its greedy reentry parser has pending strings epsilon, 1, 101. The table shows emitted input tokens and new pending string.

| Pending | Read X | Read K |
| --- | --- | --- |
| epsilon | X; epsilon | XX; 1 |
| 1 | epsilon; 101 | J; 1 |
| 101 | J; epsilon | JX; 1 |

Every row is an exact word identity. On exhaustion, append the pending string as terminal epsilon, 1 or 101. Thus the parser constructs a code in (X|J)*(epsilon|1|101) with exactly the original bit word. Each K contributes one separator, and pending 1 or 101 accounts for one separator. For any input list O and initial pending p, the number of emitted J plus the final pending indicator equals #K(O)+[p nonempty]. This is proved by induction over the token list. In particular with initially empty pending:

- If O ends X, the parser ends epsilon or 101, so the existing linear exit theorem gives an unconditional second B exit into C with its exact primitive count for every such O. No nonlinear recursion is required.
- If O ends K, the parser ends 1, and its number of J is exactly #K(O)-1. This is a strict rank decrease relative to the output separator count, even when the tape grows. It supplies a well-founded induction parameter for terminal reentry.
- The parser also takes a nonempty pending p; this is useful for the leading-double case rather than rederiving its word decomposition.

The local theorem `parseOutput_input` is axiom-free; the rank and exact exit results use at most propext and Quot.sound. All proof code is in the two modules and audit root [PairedGapReentryAudit.lean](PairedGapReentryAudit.lean).

**Important limitation:** the rank identity does not yet bound the separator count of *arbitrary nonlinear terminal carry outputs*, and is not by itself a termination proof for all terminal codes. Nonlinear C returns can have internal zero defects; the naive hypothesis that every such output is an ordinary (X|K)* tape is false. For example, LB B-exit on tokens J J X J X J X X X J X X X followed by 1 takes 30675 moves, returns C, and starts 0101001010. RD also has examples. These are exact macro computations (not authenticated blank paths); the protected suffix theorem is a means to handle such defects without pretending they vanish. The candidate full section language V is not contradicted by this prepared exit. Its all-time closure remains unproved.

## Exact left sweep transducer

For an ordinary section B0 with left word beginning 1 and ending 1, no 00, 111 or 11011, tokenize the word as initial 1 or 11 followed by X=01 or Y=011, where successive double separators have at least one intervening X. Consume the current blank and initial 1 to enter B with right word 01; with initial 11 enter D with right word 001. Each legal forward transition below prepends its output word to the right half:

| State | token | next | output | moves |
|---|---|---|---|---:|
| B | X | B | 01 | 2 |
| B | Y | D | 001 | 3 |
| D | X | F | 11 | 2 |
| F | X | B | 00 | 2 |
| F | Y | D | 000 | 3 |

D on Y is excluded by the grammar. A guarded exceptional prefix 10010101 (eight input cells) plus the current blank has a fixed 21-step left-exit entry to B with right word 001100011001. **Correction for the seam:** if the consumed prefix's final 1 is the first of a double, consume the extra 1 via B1 (one move), prepending 0 and entering D. This is necessary, for example on 100101011. Subsequent token transitions are identical. Thus the left phase is completely classified for the candidate V language (including its exceptional prefix). This leaves a reversed five-edge graph for the right phase, with right input blocks 01, 00, 001, 11, 000, then one of the initial-prefix output words. Rightward initialization consumes the blank in state B,D,F. No E0 dependency in the left transducer.

The linear and protected exits plus rank parser are suitable for a proof over the reversed graph. The unresolved subproblem is a ranked output contract for the terminal grammar (X|J)*1 with multiple separators, including zero-defect branches. Prefix-only saturation overapproximates dependencies and produces spurious terminal paths. Do not treat those as actual halting runs. Aim for a correlated grammar or a well-founded carry contract, not another longer bounded replay.
