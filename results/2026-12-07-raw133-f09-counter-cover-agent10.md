# Raw133 F1=0RD: six unbounded counter proofs and an unconditional five-hole Cover

## Accepted result

For the five-hole partial machine `1RB0LF1RC---0RD---1LE---0LA------0RD`, every compatible completion either never halts or halts within the weighted bound 1,000,000. The kernel-accepted theorem is `BB6.Agent10Raw133F09Closed.cover` in [Agent10Raw133F09Closed.lean](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133F09Closed.lean). The exact receiver [V20](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133Join6V20.lean) consumes this theorem and reduces the E0=0LA six-hole receiving obligation to F14/F15/F16/F17/F20 at bound 2^280; the kernel checks five coarse five-hole cylinders and labelled mass 48,828,125. This is a local closure of 25^5 = 9,765,625 labelled completions relative to V19, not a global Canonical35 decrement.

## Exact decomposition

The frozen 24-child F09 discovery roster ([run 47699892581, artifact 16008482923](https://github.com/FlareZ123/bb6/actions/runs/47699892581/artifacts/16008482923)) left 271 distinct literals. Targeted block-RLE and phase-block automata furnish 265 additional checked FAR certificates, producing [conditional F09 parent](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133F09.lean), run [47757971809](https://github.com/FlareZ123/bb6/actions/runs/47757971809), artifact 16033284039. Its six exact premises are:
```
1RB0LF1RC---0RD0LD1LE0RB0LA1LB0LE0RD
1RB0LF1RC---0RD0LD1LE0RB0LA1RA0LE0RD
1RB0LF1RC---0RD0LD1LE0RB0LA1RC0LE0RD
1RB0LF1RC---0RD1RC1LE0RB0LA1LC0LE0RD
1RB0LF1RC---0RD1RC1LE0RB0LA1RC0LE0RD
1RB0LF1RC---0RD1RF1LE0RB0LA1RC0LE0RD
```
All have an undefined B1 transition. A proof that the partial machine never encounters that query establishes nonhalting of every completion, including an immediate-halt assignment.

## Counter mechanism

The first three share a right digit encoding 0 = 000 and 1 = 010. At A0 with blank left tape the outer section is 001 (0101)^n followed by the encoded finite Boolean word, with infinite blank padding. The blank computation enters this section after nine steps. The C scan copies an arbitrary number of four-bit blocks to the left, scans an arbitrary run of leading one digits and changes the first zero digit to one. The A1 return pops those one digits as zeros and restores the four-bit blocks. This is exact binary increment (with arbitrary zero extension), not a bounded simulation. The E1=1RA variant performs two increments before the return; the other two perform one. Each outer return adds one block. The core theorem `outerStep` maps every finite word and every n into the next section by a positive finite defined-transition run. Thus induction on step count (via `never_of_section`) excludes B1 forever. See [F09CounterCore.lean](../im-results/agent30-raw133-0la-neighbor/F09CounterCore.lean), commit 4d194414a430a17898bbe168d713021b1f9166e0.

The other three use a nested counter with a left token word (0 = 1001, 1 = 1101), a transferred four-bit block prefix on the right, and an arbitrary encoded right counter. The invariant is a union of outer sections and these inner sections. A left one token is transferred into the prefix; a left zero token triggers a right increment, resets the transferred prefix as left zero tokens, and changes the digit to one. When the left word is empty the outer section grows. The crucial theorem is `progress`, a positive defined-transition successor in the union for every section. There is no need to prove termination of the internal counter: even an infinite sequence of inner sections establishes nonhalting. The C1=1RF variant is handled by an explicit zero lookahead. See [F09DoubleCounter.lean](../im-results/agent30-raw133-0la-neighbor/F09DoubleCounter.lean), commit 50f3ee7c6fe736f1548c4bfd25c48295ebec752b.

All exact block transitions are verified in Lean, the unbounded scans and pops are proved by induction over list length or repetition, and blank padding is handled by the stack equivalence relation. Both variants' Covers quantify over all compatible total machines and arbitrary bounds. Neither proof relies on simulation length or a guessed growth trend.

## Acceptance and reproducibility

* Counter source closure [47760894175](https://github.com/FlareZ123/bb6/actions/runs/47760894175), artifact 16034086798, SHA-256 `05af5ffc908f214451843de92ca22c066465a6049def9ab7d3c51181ba3a7284` (Lean 4.36.0-rc2; standard Lean axioms only). The preceding run 47760377727 compiled both roots but failed the audit's requested root theorem count; rerun with the correct count passed.
* Exact F09 parent and V20 integration [47761262463](https://github.com/FlareZ123/bb6/actions/runs/47761262463), revision 409cc86f46ed0ae9139ae531dc52861b201dbf4e, artifact [16035400187](https://github.com/FlareZ123/bb6/actions/runs/47761262463/artifacts/16035400187), SHA-256 `a7d947ffd802a0ad883dc63818cab83cd74972b67876373be78847e1d6e5e00d`. `fine_exact` and `fine_reverse` check both directions of the exact table match, `fine_discharge` proves all six premises, and `cover` obtains the unconditional F09 theorem. Receiver pins are [here](../im-results/agent30-raw133-0la-neighbor/join6-v20-pins.json).
* The exact value of BB(6), the Raw133 parent Cover, and the global frontier remain open.
