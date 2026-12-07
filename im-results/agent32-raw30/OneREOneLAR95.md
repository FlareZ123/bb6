# Row 95: correlated paired-zero/quadruple-one return language

Literal: `1RB1LF_1RC0RB_0RD1RE_1LB0LD_1LA1LD_---1LE`.
The only hole is F0.

Use nearest-first zipper words with the head included in L, excluded from R. Let P=(1|00)*, Q=(0|1111)* and T=epsilon | 0Q | 01^+Q. At state A, the following four classes are closed under positive-duration return (zero extension at finite tape boundaries is explicitly justified by the existing padded-reachability theorem):
- A(0P, epsilon);
- A(0P, 1^(4k+4) T), k>=0;
- A(11P, 1Q);
- A(11P, 1^(4k+1) 01^+Q) provided P begins zero or is empty.

The exceptional run can occur in the second right one-run only; the correlation with exactly two initial left ones is necessary. A1 with an initial single left one is excluded, and all intervening instructions are defined. The proof does not extrapolate from finite traces.

For the A0 sweep, B1 erases all 4k+4 ones, and the next B0 reaches C with left frame 10000W, W in P, and the scanned cell in the right input U. Exact local returns from C with that frame, where Z=00W, are:
- U=10V: A(1100Z,1V) in 2;
- U=11V: A(11Z,101V) in 8;
- U=0111V: A(1100Z,101V) in 14;
- U=001V: A(11Z,1001V) in 12;
- U=000V: A(11100Z,1V) in 5.
Here the C input has scanned cell excluded from the fixed left frame and included in U. The first four constructors of the language, split according to their next bits, cover all C cases. The left frame has at least four zeros, so the exceptional outputs have exactly two initial ones. A0 on blank right returns in 7.

For A1, the 11 prefix is handled by the 3-step left return across two zeros; this consumes the exceptional phase. Three initial ones either meet at least four zeros (13 steps), or two zeros followed by a positive one-run (14+n for n+1 ones). Four or more initial ones use D1's arbitrary-length erasure sweep (8+n for n+4 initial ones). Each nonexceptional A1 output has an ordinary Q tail, because the two deposited ones and the two old head/right ones combine into a quadruple.

The locally checked Lean 4.36.0-rc2 proof in Raw30OneREOneLAR95.lean establishes `goodReturn` for every word in these languages, `arbitrary` for arbitrarily long positive blank-root runs, and provides the original-machine bridge `never`. Local core uses copied SweepPumping and Raw45PadZipper definitions; original-source CI succeeded.

Row 95 original-source theorem `BB6.Agent32Raw30OneREOneLAR95.never` accepted in run [47758583881](https://github.com/FlareZ123/bb6/actions/runs/47758583881), pinned source `34654117f65919d6f9684818971418b17ac8cde7`, artifact `16033317542`, ZIP SHA256 `0f10650ac873158341fca82d79577a5614de6cd251a6137dbaebe6cbce91796e`. The compiled proof uses the existing Raw45PadZipper equivalence bridge and standard axioms only. This eliminates all 25 F0 completions of row 95; no receiving child Cover or global decrement yet.
