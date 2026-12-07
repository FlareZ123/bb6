# A01 two-gap carry invariant (kernel-checked)

Two exact partial tables (F1 undefined):

- p96: `1RB0LB1RC0RB0RD0RF1LE0LD0LA0LD1RB---`
- p97: `1RB0LB1RC0RB0RD0RA1LE0LF0LA0LD1LE---`

For each table, all compatible completions are nonhalting on the blank tape. The Lean theorem is `BB6.Agent10A01Gap.never`, with `cover` giving a weighted Cover for arbitrary bounds. Locally checked with Lean 4.36.0-rc2 using the accepted dependency closure 47760894175, artifact 16034086798. Standalone CI run 47895046056 succeeded; compiled artifact 16094501248, SHA256 cacc4acb75847d0c120c896b1dfed970ef6b9c3cd96a3b90f62f5b33effea598. The receiving integration is still pending.

Write a right tape as successive gap lengths g, encoded by 0^g1. The invariant consists of arbitrary words of gaps 1/2, plus words having one gap 3 preceded by a prefix P in (2|11)* and followed by arbitrary 1/2 gaps. At a blank-left A section the scanner recognizes tokens 2 and 11. The macro laws (proved on arbitrary prefixes and arbitrary remaining binary tape tails in Lean) are:

- P or P1 with no further nonblank bits -> 21 P or 21 P1.
- P3 T -> 2 P 2 inc(T).
- P12 T -> 2 P 11 inc(T).

Here inc increments the first gap, if any; on the actual tape it prefixes one zero. The token prefix before a newly introduced 3 belongs to (2|11)*. The first two cases remain in the clean language. The two carry cases eliminate the old trigger and introduce at most one new 3. Every section has strictly positive duration. Blank tape is the clean empty word. Hence no finite halting computation exists, independently of the missing F1 transition.

The proof directly computes the finite macro steps, inducts on token sequences, and composes them by the existing sound zipper and blank-padding lemmas. Local Lean axiom audit: section3, section12, cleanProgress and never depend on propext and Quot.sound; cover additionally uses Classical.choice. No sorryAx or native_decide.

This resolves 2 of the 22 A01 candidates remaining after the local second-stage FAR search (530 initially); the whole A01 six-hole receiver and the seven-hole E0=0LA parent remain open. No global decrement claimed.
