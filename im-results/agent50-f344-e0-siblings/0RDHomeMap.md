# Two exact Raw0 E0=0RD nonhalting proofs by a shared return language

**Tables (one hole C1):**

- 12897: `1RB0RC0LA1RD1LD---1LE1RF0RD0LE1RB1RA`
- 12901: `1RB0RC0LA1RD1LD---1LE1RF0RD0LE0LF1RA`

These are two of the three exact unresolved leaves in the 0RD bank of run 47021860880 (roster recovered from run 47022667085). They are not a full cylinder decision. The mathematical argument below proves nonhalting for every completion of the C1 hole; separate FAR certificates are supplied for original-source Lean checking.

## Exact return dynamics

Both machines enter state E scanning a blank immediately to the left of the word `11` at primitive step 5: A0, B0, A1, C0, D0. The left tape is blank. Write the right tape in **nearest-first** order as a finite word padded with infinitely many zeros, and call such an E configuration home.

At home E0 advances right to D. During the subsequent right scan, every cell passed is set to 1. The effective advance transitions are D1→F, F0→B, F1→A, A0→B, B1→D. For the second table, F0→B is a three-step macro: F0 writes 0 and moves left to the previous (1) cell in F; F1 moves right to A; A0 writes 1 and moves right to B. The preceding D1 establishes the necessary left 1. Thus the effective advance in both machines is identical, and the extra two steps never query C1.

Every complete carry word from D back to D is either `101` or `1101`. After a finite sequence u of these carry words, the first terminal pattern is one of the following (v is the untouched arbitrary tail).

| Input at home | Output at next home |
|---|---|
| u 0 v | 0^len(u) 1 v |
| u 100 v | 0^len(u) 011 v |
| u 1100 v | 0^len(u) 0011 v |
| u 1110 v | 0^len(u) 0011 v |
| u 1111 v | C1 queried (must exclude) |

Proof of terminal cases: D0 writes 1 and moves left to E. B0 writes 0 and moves left to A on a passed 1, A1 clears it and moves right to C on the 0, C0 writes 1 and moves left to D, D0 writes 1 and moves left to E. A1 instead writes 0 and moves right to C on the next symbol; when that symbol is 0, C0 and D0 again create two adjacent 1s and enter E on the preceding passed cell. If that symbol is 1, the hole is queried. In all safe cases E1 clears all previously passed 1s until reaching the original home blank, without touching the blank tape farther left. The finite prefix u cannot be infinite because the original tape has finite support and both carry words begin with 1. Every safe macro has positive finite primitive cost and changes only the displayed finite prefix. The returned tape has finite support.

## Inductive DFA invariant

Read the right tape nearest-first (LSB first). Use this complete DFA with start 0 and accepting states F={0,1,2,3,4,6,8,9}.

| State | 0 | 1 | Accepting |
|---:|---:|---:|:---:|
| 0 | 1 | 1 | yes |
| 1 | 2 | 3 | yes |
| 2 | 4 | 5 | yes |
| 3 | 6 | 4 | yes |
| 4 | 1 | 7 | yes |
| 5 | 7 | 1 | no |
| 6 | 1 | 8 | yes |
| 7 | 7 | 7 | no |
| 8 | 3 | 9 | yes |
| 9 | 6 | 7 | yes |

Acceptance is unchanged by appending a zero, as is directly checked for all ten states, so the finite representative of an ultimately-zero word does not matter. The authentic seed `11` reaches state 3, which accepts.

Induction on the number of carry blocks uses the pair (DFA state after reading u in the input, DFA state after reading its all-zero replacement). The only live pairs are (0,0), (5,4), and (8,1). The sink 7 is rejecting and absorbing. The finite calculation is:

| Pair | carry 101 | carry 1101 | terminal 0/1 | terminal 100/011 | terminal 1100/0011 | terminal 1110/0011 | bad 1111 input |
|---|---|---|---|---|---|---|---|
| (0,0) | (5,4) | (8,1) | (1,1) | (4,4) | (1,1) | (1,1) | 7 |
| (5,4) | (5,4) | (8,1) | (7,7) | (4,4) | (1,1) | (1,1) | 7 |
| (8,1) | (8,1) | (7,2) | (3,3) | (1,1) | (7,7) | (7,7) | 7 |

An input prefix reaching 7 cannot have an accepting extension; discard that branch. At every remaining terminal, input and output reach the **same state**, so appending the same arbitrary suffix preserves acceptance. The bad pattern always reaches the rejecting sink and is impossible on an accepted word. This proves closure for all finite carry lengths, not merely sampled words.

By induction on home returns, both machines avoid C1 forever. Since each return uses a positive finite number of primitive steps, the primitive execution never halts for any compatible completion.

## Independent FAR bridge

The reverse DFA is the subset automaton of the 10-state language: start with F; push b maps a subset X to {q : delta(q,b) in X}. This gives 40 states with a blank 0 loop. Exact FAR saturation on the reflected first table is safe (7 rounds). For the second, retaining the previous edge in the subset DFA gives 80 states; safe deterministic congruence merges reduce it to 42. The exact two witnesses are in `home_map_hits.json`; `check_home_map.js` validates the finite return-language proof and independently runs the exact FAR saturation on both. The existing `FastFAR` Lean checker consumes independently reconstructed masks. No inference from finite simulation is used in acceptance.

The automaton was discovered by bounded backward classification of the strictly increasing numerical return map and merging equal three-bit residual truth tables (2^16 bound). This is only the discovery procedure. The displayed three-pair induction proves the unbounded invariant directly. Source gate pending at initial commit.
