# Raw0 DFA-8 implication-encoding outcomes

These receipts were reconstructed from the exact Actions artifacts, not from job
conclusions. Both implication searches started at DFA 8 only; the new
--min-dfa plumbing is visible in the solver log header/attempt lines.

| Target | Workflow run | Original | Reflected | Candidates |
|---|---:|---|---|---:|
| F344 | 46202832626 | UNKNOWN (180 s timeout) | UNKNOWN (180 s timeout) | 0 |
| F368 | 46202835862 | UNKNOWN (180 s timeout) | UNKNOWN (180 s timeout) | 0 |

Both solver logs terminate with NO_SMT_CERTIFICATE. These are bounded search
misses, not UNSAT results and not machine verdicts.

The Actions jobs were marked failed after the solver step succeeded because
the newly added regression test encoded literal backslash-n sequences instead
of line breaks. The fixture was corrected in commit
a2d3e35fc988cb74c51510299d3da5c50a0c28e6. The raw solver artifacts remain the
source of truth for the outcomes; see the adjacent JSON receipts.
