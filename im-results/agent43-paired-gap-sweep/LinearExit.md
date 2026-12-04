# Exact linear exits with arbitrarily many separators

Notation and literal semantics: [BoundaryCarry.md](BoundaryCarry.md). This extends the one-separator analysis to the entire regular language (01|10101)*(epsilon|101), for all three variants and their mirrors. No limit on number or length of separators. It does not yet include every terminal-carry case.

Write X=01, J=10101, K=01011 (nearest-first). For right exits from B, define the map from input grammar to output and cost recursively:
- epsilon -> X, cost 3;
- terminal 101 -> K, cost 19;
- Xw -> X u, cost n+4, if w -> u cost n;
- Jw -> K u, cost n+20, if w -> u cost n.

All returns have state C. The proof is exact arbitrary-opposite-tail composition, not a finite-word extrapolation. For Xw, B0 and C1 move left and leave the right continuation 01. The inner exit on w returns C with u; C0,A1 then prepend X to u. For Jw, the five left moves B1,D0,E1,F0,C1 leave the right continuation 00110. After the inner C return, the five right exits on that continuation cost 1,1,3,3,7 and prepend K to u, independently of u. Base epsilon and 101 take 3 and 19 steps, respectively; the latter does not query E0. This proves the formulas by grammar induction. For example B on X^a 1 X^b, b>=1, returns C with X^(a+2)1X^(b-1) at cost 4(a+b)+15. C on 1w returns A with 1u at cost n+2. The previous terminal-separator theorem applies when b=0.

The source [PairedGapExit.lean](PairedGapExit.lean) formalizes the regular-language rule and the prior terminal carry in the existing literal runner. Source submitted for compilation; until an accepted CI receipt, report it as an unverified Lean candidate backed by the direct derivation.

## Exact left sweep transducer

For an ordinary section B0 with left word beginning 1 and ending 1, no 00, 111 or 11011, tokenize the word as initial 1 or 11 followed by X=01 or Y=011, where successive double separators have at least one intervening X. Consume the current blank and initial 1 to enter B with right word 01; with initial 11 enter D with right word 001. Each legal forward transition below prepends its output word to the right half:

| State | token | next | output | moves |
|---|---|---|---|---:|
| B | X | B | 01 | 2 |
| B | Y | D | 001 | 3 |
| D | X | F | 11 | 2 |
| F | X | B | 00 | 2 |
| F | Y | D | 000 | 3 |

D on Y is excluded by the grammar. Each row is a direct literal left-moving trace. A guarded exceptional prefix 10010101 (eight input cells) plus the current blank has a fixed 21-step left-exit entry to B with right word 001100011001; subsequent token transitions are identical. Thus the left phase is completely classified for the candidate V language (including its exceptional prefix). This leaves a reversed five-edge graph for the right phase, with right input blocks 01, 00, 001, 11, 000, then one of the three initial-prefix output words. Rightward initialization consumes the blank in state B,D,F. No E0 dependency in the left transducer.

The arbitrary many-separator linear exit solves the nonterminal part of the right boundary grammar. The remaining unresolved subproblem is the general terminal grammar (01|10101)*1 with multiple separators. B-return exceptional leading zeros appear in samples; blindly allowing arbitrary such prefixes is unsound. A finite quotient incorporating the linear language and one-separator carry still admits false terminal paths because it loses input/output correlations (including saturation of double separators and prefix defect counts). Do not count those as actual halting runs. The next step is a counted contract for the terminal grammar, preserving the exceptional-prefix guard and exact macro composition, or a stronger invariant with explicit rank. No global decrement.

## Kernel check

Lean source closure passed in [run 47319819861](https://github.com/FlareZ123/bb6/actions/runs/47319819861), pinned to `f710e510c2d84eda75132ca70c1d16eff9ddc052`. This checks the arbitrary-length exit and recursive carry theorems; it does not prove a global invariant.
