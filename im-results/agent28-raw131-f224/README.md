# Raw131 archived F224: exact A0 section decision reduction

Machine `1RB1RA1RC0RE0RD1LE0LE---1LF0LC0RA1LC`. F224 remains undecided. The source-checked theorem `BB6Coverage.Agent28Raw131F224.never_iff_no_bad_section` is an exact equivalence between universal nonhalting of compatible completions and avoidance of the right prefix `001` at reachable A0 sections satisfying the left grammar. This is a reduction, not an unconditional nonhalting certificate. Both modules compiled locally with Lean 4.36.0-rc2 against original SweepPumping dependencies from artifact 15236094425. Axioms `[propext, Quot.sound]`. Source commits 7b5b39d15eade1a56741cf56e2fb2e9717ccbd86 and 68fc7adf4c3eb1e0f937c9eb570c425afa331245.

## Exact sections and transfers

The seed is reached after 13 ordinary moves: state A, left list `011110`, right empty. Left lists include the scanned cell, both lists nearest first. The left grammar is `0 1^a (0 1^b)* 0^c`, a>=1, each b>=2, c>=0. Write a section as A(0L,R). The exact primitive entry phases are:

- R=10V: in four moves reach A(101L,V), then A1 scans right to the next zero.
- R=11V: in seven moves reach C(L,110V).
- R=01V: in four moves reach C(1L,01V).
- R=000V: in six moves reach C(1L,110V).
- R=001V: three defined moves lead to D1, the fourth query fails.

Short explicit blank-boundary lists are also covered. From C, each pair of left ones is removed, prepending 01 on the right. A unary run of length 2k+1 followed by zero transfers to F with right prefix 11(01)^k in 2k+2 steps. A positive even run of length 2k transfers to F with prefix 1(01)^k in 2k+3 steps. F consumes the next left 1 and prepends 1 before re-entering C; the next run has at least two ones by the grammar. At the blank boundary F0 returns to A1, which scans right through the leading run to A0. This proves positive-cost section closure whenever the bad prefix is absent, with no assumption on deeper right bits. The reverse implication completes the hole with halt, proving that any genuinely reached bad section gives an actual halting completion.

## Remaining obligation

Prove avoidance of `001` at all reachable sections, or find a reachable bad section. In an exploratory simulation, internal right zero gaps were of length one or two; double gaps were preceded by one or three ones and followed by a singleton run. Right terminal runs were length three. These observations are not proven invariants; some simple local grammar hypotheses fail on prepared sections. Bounded primitive inverse-stack searches did not close. Use the exact section macros for a stronger right-word grammar or a reachable section abstraction. Do not treat this as a closed Raw131 leaf.
