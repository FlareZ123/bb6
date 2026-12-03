# 0RC: an inductive proof of nonhalting for the last open leaf 19496

Machine: `1RB0RC0LA---1LD1RF1LE0LD0RC0LD1LF1RA` (B1 is the only hole). The argument is uniform over all completions. Bits are written nearest first, with infinitely many trailing zeroes.

## Return map

At an E0 home the left tape is blank and the right word is w. From the initial blank configuration, five steps reach E0 with right word 11. E0 moves right in C. The right scan has two carry blocks: 10 and 111. Reading 10 uses C1,F0,F1,A1 and leaves 10 behind; reading 111 uses C1,F1,A1 and leaves 110. Both resume C at the next bit. The terminal 0 uses C0 and begins the left sweep in D. The terminal 1100 uses C1,F1,A0,B0,A1,C0,D0,E1,D1 and leaves 0011 behind, beginning the sweep in D immediately before the terminal block. The alternative 1101 would query B1.

The D left sweep maps each previously passed 10 block to 01 (D0,E1) and 110 block to 001 (D0,E1,D1). On the original home blank, D0 writes 1 and moves left to E on a new blank. Thus with u a concatenation of 10 and 111, and phi(10)=01, phi(111)=001, the exact safe maps are

- u 0 v -> 1 phi(u) 1 v
- u 1100 v -> 1 phi(u) 0011 v.

The exceptional terminal u 1101 v is excluded below. Because the tape has finite support, the carry scan always terminates. The first return from 11 produces 10011 (the right word at the new home).

## Normalize the growing prefix

Write H(k,z) for a home with right word (10)^k 01 z, k>=1. The seed 10011 is H(1,1). Its first safe return has word (10)^k 111 z. The next return reads the k copies of 10 and the initial 111, then applies the same scan to z. The resulting home is H(k+1,S(z)), where

- S(u 0 v)=phi(u) 1 v,
- S(u 1100 v)=phi(u) 0011 v.

The exceptional terminal is still u 1101 v. The growing prefix itself introduces no exception.

## Regular invariant of the normalized word

Take the DFA starting at 0, with flattened transitions for 0 and 1 respectively

`[1,1,2,3,4,5,4,4,6,7,7,6,8,0,7,7,1,7]`.

Accepting states are 0,1,2,3,4,6,8. The seed 1 is accepted. Appending a trailing zero does not change acceptance from any state. State 7 is a rejecting sink.

The following table computes the paired DFA states of the original and transformed prefix.

| Pair | Carry 10/01 | Carry 111/001 | Terminal 0/1 | Terminal 1100/0011 | Bad 1101 input |
|---|---|---|---|---|---|
| (0,0) | (2,3) | (4,5) | (1,1) | (6,6) | 7 |
| (2,3) | (7,7) | (0,0) | (4,4) | (1,1) | 7 |
| (4,5) | (7,7) | (7,7) | (6,6) | (7,7) | 7 |

Consequently an accepted input can never take the bad terminal or enter a carry pair whose first component is 7. Every safe terminal has identical paired states, and appending the same untouched suffix preserves acceptance. Induction on the finite carry length proves S preserves acceptance, and induction on home-return pairs proves infinitely many positive-cost primitive returns without querying B1. This is not a finite simulation argument.

## Independent FAR witness

The full home language is the union of 11 followed by zeroes, (10)^+ 01 L_z, and (10)^+ 111 L_z. Reversing a finite automaton for this language yields a 77-state subset automaton. Keeping the last DFA edge yields 154 states. Safe deterministic congruence merges reduce the FAR certificate to 100 states. Exact saturation succeeds in 9 rounds. Its full transition table is stored in home_map_hits.json; check_home_map.js checks the finite invariant and exact FAR separately; home_resume.py emits independent Python masks for kernel checking. A successful leaf bank does not alone establish the parent-cylinder bound.

Discovery of the nine-state language used bounded backward classification of the normalized return map, merging residual truth tables. The induction above, not that bounded classification, is the proof.
