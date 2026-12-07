# Universal parser with one-bit right guard closes the Raw133 F03 cylinder

**Theorem.** For the partial six-state machine
`1RB0LF1RC---0RD1RD1LE1RC0LA0RE1LA0LD`,
all 25 completions are nonhalting. The exact five-hole F03 parent
`1RB0LF1RC---0RD---1LE---0LA------0LD`
has an unconditional weighted Cover at 1,000,000.

The proof is not a simulation cutoff or a finite-state approximation of a bounded tape. It uses exact arbitrary-tail macros and a universal automaton on finite left words, with the right stack providing one bit of correlation. At the A0 section write the right word as 00U (including the scanned cell) and let G_i(L) be the parser predicate for the left word. The invariant is G_1(L) and (U begins in 0 or G_3(L)), treating implicit blank cells as zeros.

| Parser mode | Successors on 0 | Successors on 1 |
|---|---|---|
|0|2|1|
|1|3|0|
|2|5|0|
|3|4|3|
|4|1 and 3|0|
|5|5|5|

The accepting terminal set is {1,3,4}; every successor must accept. This condition is invariant under appending blank zeros. In particular the 4→{1,3} transition on 0 is universal, not an existential choice.

The push macro consumes right pairs a1, a delimiter 10, and a finite unary run followed by 0. It pushes a positive zero run, the reversed pairs 1a, and 11 onto the left stack. If any pair has a=0, both output predicates G_1 and G_3 follow from input G_1. Otherwise the right head is 1 and the input guard supplies G_3. The final 11 sends modes 1,2,4 to 1 and mode 3 to itself.

The pop macro consumes pairs until delimiter 00; the left parser on 1L then consumes tokens 01,11,1001, which all reset mode 0. The forbidden terminal 00 maps to failure 5. The safe terminal 101 yields G_3(X), hence G_1(0X), with right head 0. The safe terminal 1000 yields G_1(X) and G_3(X) simultaneously. These exactly match the two primitive-machine return macros. All parses terminate on eventually-zero words; the macro costs are strictly positive. Blank entry after nine steps satisfies the invariant. Thus there are arbitrarily long defined primitive prefixes without consulting the B1 hole, and the argument transports to every compatible completion.

**Formal artifacts.** [Detailed derivation](../im-results/agent30-raw133-0la-neighbor/F03LastPairAtoms.md), [arbitrary-tail calculus](../im-results/agent30-raw133-0la-neighbor/F03LastB1Return.lean), [invariant and arbitrary-B Cover](../im-results/agent30-raw133-0la-neighbor/F03LastB1Invariant.lean), [receiving parent theorem](../im-results/agent30-raw133-0la-neighbor/F03Closed.lean). The source gate [47743196809](https://github.com/FlareZ123/bb6/actions/runs/47743196809) passed at 8ac507dfaa430775107579f06ec2787831a0844e, artifact 16026263551, SHA256 4c014f9990f46f77c451fc32bf9d766cd351a3abc27de67f061a3ec31141bf6f. It reuses the already accepted F03OneGraft and audits exact table equality, nonhalting, and parent Cover, excluding unapproved axioms.

The entire 25^5 = 9,765,625 labelled F03 cylinder is covered at the stated bound. This is a local Raw133 reduction; the parent six-hole join and global canonical reduction require their own accepted receiving proofs. It does not determine BB(6).
