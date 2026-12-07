# F17 final two residuals: exact-stack P-automata discovery
Agent 30, 2026-12-07. The two literals are the exact r0 and r5 obligations of Agent10Raw133F17Two.lean. Both have finite inductive nonhalting witnesses. This is a leaf proof candidate pending original-source Lean acceptance and exact receiver consumption.

| residual | left suffix bits | left/right DFA states | abstract configurations | stack edges |
|---|---:|---:|---:|---:|
| r0 | 18 | 141 / 210 | 1626 | 416 |
| r5 | 14 | 206 / 110 | 4260 | 382 |

A fixed-width two-sided window or small SAT abstraction loses important cross-tape correlations. Instead saturate a pushdown P-automaton keeping the right stack exact, with a left suffix summary and learned inverse push edges. Reverse-determinize the accepted right languages, then independently compute the ordinary finite BiDFA fixed point. The resulting DFA pair is checked by the existing RadixBiDFA proof, not by trusting this discovery algorithm. The blank edge is treated separately from an ordinary pushed zero. No finite trajectory inference is used.

Reproduce with `python f17_pushdown.py /tmp/f17-pushdown-generated` from this directory. The manually dispatched `raw133-f17-pushdown.yml` workflow compiles the original source closure, checks all emitted rows, and produces both weighted Covers. The parent joins and canonical frontier promotion are separate steps. Until their source gates pass, do not claim a canonical decrement.
