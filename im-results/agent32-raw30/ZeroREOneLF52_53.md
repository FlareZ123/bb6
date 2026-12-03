# Paired-word invariant for 1LF rows 52 and 53

Two exact partial tables in discovery 46865799811:
- 52: `1RB0LE1RC0LB0RD0RE1LB---1LF0RE1LA---` (D1 and F1 unassigned).
- 53: `1RB0LE1RC0LD0RD0RE1LB0LB1LF0RE1LA---` (F1 unassigned).

These are not merely long-running computations. Both have a closed tape-language invariant, with positive finite returns to A. Nearest-first left list includes the scanned cell, right list excludes it; empty lists mean implicit blank.

Let P be the language (0|11)*. At state A, require L in P and R=11V for an arbitrary finite V. Both literal blank runs enter A([],1101111) at transition 15. The invariant is deliberately much broader than the observed exponentially growing right run. No bound on run length is required.

## Exact local kernels

For both tables, and arbitrary untouched tails X,Y:

- A(11X,Y) -> A(X,11Y), 4 transitions.
- A(0X,11Y) -> B(X,001Y), 3 transitions; same with empty X and omitted initial 0.
- B(11X,00Y) -> B(X,0000Y), 2 transitions.
- B(0X,00U) -> E(head0(U) 0 11 X,tail(U)), 5 transitions; same with empty X and omitted initial 0. Here head0 defaults to 0.
- E(1 0 X,U) -> E(head0(U) 00 X,tail(U)), 1 transition.
- E(00X,Y) -> A(X,11Y), 2 transitions.

The difference in B1 is immaterial: row 52 takes B1,B1; row 53 takes B1,D1. Both write two zeros, move two left and return to B. Row 52 never uses D1, and neither uses F1.

## Induction

At A, if L starts with 11, the first kernel pops a pair. Otherwise use the second kernel. At B, induct on the number of initial 11 pairs of L; the third kernel removes a pair and preserves the 00 right guard. The first 0 (possibly implicit) permits the fourth kernel and leaves the residual X in P. At E, induct on the finite right word U, consuming initial 1 symbols with the fifth kernel while accumulating zeros in X. At the first zero (possibly implicit), the sixth kernel returns to A. The residual left list remains in P because prepending 0 and 11 preserve P; right starts 11. All paths contain a positive number of defined transitions. Induction on returns therefore yields arbitrarily long fully defined blank prefixes, and determinism gives nonhalting of every compatible completion.

This proves both all-time nonhalters, covering 25² + 25 = 650 disjoint literal completions of the two discovery leaves (not new global TNF representatives). The arithmetic count concerns distinct cut cylinders in this exact child, not an accepted parent Cover.

Original-source Lean candidate: [Raw30ZeroREOneLF52_53.lean](Raw30ZeroREOneLF52_53.lean), theorems `BB6.Agent32Raw30ZeroREOneLF52_53.LF52` and `LF53`. The finite kernels and blank entry were independently tested in JS (30 cases, opaque-tail or explicit empty boundary); the mathematical argument is inductive, not based on fitting a simulation. Kernel acceptance pending.
