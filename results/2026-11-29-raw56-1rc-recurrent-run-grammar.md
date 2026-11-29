# Two exact nonhalting cylinders in Raw56 E0=1RC

## Theorem

Under the original six-state, two-symbol blank-tape semantics, every full machine compatible with either of the following partial tables is nonhalting:

- global canonical open index 22936: `1RB0RF_1RC1RF_0RD1RA_1LD1LE_1RC0LE_---0RD`
- global canonical open index 22926: `1RB0RF_1RC0RE_0RD1RA_1LD1LE_1RC0LE_---0RD`.

Both leave F0 undefined. The indices refer to the frozen canonical Raw56 E1=0LE open list (SHA256 aba63f28439c707c3343fd4ff53f66717d5924b88b1aa8012947f6039e0da7ef).

## Proof by recurrent run grammar

For 22936 let C(L,R) denote state C with nearest-first left word L (excluding scanned cell), and head-inclusive right word R. Beyond both finite words the tape is blank. The positive-time epoch language is

```
C(11, 1^(3n+4) (0^g 1^(3m+3))*)
n,m >= 0; each g > 0 with g = 0 or 1 (mod 4).
```

An exact 580-step blank execution enters it with right run lengths
`16,4,6,4,3,5,3` (starting with a one run).

The inductive proof uses the auxiliary left language
`1^(1+4a) (0 1^(2+4b))* 0 111`, with independent nonnegative parameters. A five-step rightward scan consumes three ones, pushes 101 onto the nearest-first left word, and preserves the auxiliary language. A six-step passage across a single zero followed by at least three ones pushes 1111. These two framed identities are definitional in the original zipper interpreter.

When a positive gap is not one, it is at least four. The scan stops at a pair of zeros, leaving a left top of length 4+4a. The left-return macro removes the top one-run of length n+1 and a separator, generates a zero-run of length n followed by a triple of ones, and consumes two zeros of the old right word. The recurrence is justified by the exact one-cell E sweep. The next left top has length 3+4b. Consequently successive return gaps, after two-cell consumption, are again 0 or 1 modulo 4; zero length merges adjacent triple runs. The left-stack induction ends at the fixed bottom run of four ones. Two final turns and the exact 12-step edge identity reconstruct C with left 11 and an admissible right epoch, with a leading run at least four and 1 modulo 3. The blank-right stopping case has its own exact framed identity.

Theorem `epochStep` proves the existence of a strictly positive number of original steps to another epoch for every epoch in this infinite language. Induction on the desired prefix length and the existing original-semantics `live_of_long` theorem then prove all-time liveness; no finite-time conjecture or external decider assumption is used.

## Transfer to 22926

The only difference is B1. In the donor 22936, B1 followed by F1 is a successful two-step block precisely when the next symbol is one. In the recipient 22926 the corresponding B1/E1/E0/C0 four-step block has the same final zipper with arbitrary untouched tails. All other transitions coincide. Every successful donor block therefore transfers; a donor branch querying F0 cannot be a successful block. Concatenating positive-length successful blocks transfers liveness, and the original compatibility theorem transfers this to all total completions.

## Formal proof and reproducibility

- [Raw56LE22936.lean](../im-results/agent1-raw56/le/Raw56LE22936.lean), commit e696716294b131878dd846013ecea06480cc5291, git blob 9c9cbcbfc2acf570bf01b16579b2027d5f88a289.
- [Raw56LE1RCTransfer.lean](../im-results/agent1-raw56/le/Raw56LE1RCTransfer.lean), commit c2d41639a039a111e3567ad0bf4aedc9b1604109.
- Local Lean 4.36.0-rc2, using original accepted stuttering dependency closure from run 46231209206 artifact 15297793101 (ZIP SHA256 50e4def2cc0bcb763397837867972a683dec535a2cb6d3f83f4aeac5bd5218be).
- `BB6.Agent11Raw56.LE22936.epochStep`, `BB6.Agent11Raw56.LE22936.never`, and `BB6.Agent11Raw56.LE22926.never` compile with axioms exactly [propext, Quot.sound]. No sorryAx or native_decide.
- The full parent 1RC conditional canonical generator now consumes the two source theorems; its CI gate is run 46243053290, pending at the time of writing. No complete 1RC or Raw56 parent Cover follows yet. This result proves two individual universal nonhalting cylinders.
