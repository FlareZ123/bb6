# 1LF row 59: triple-packet language invariant

Exact literal `1RB1LE1RC0RB0RD0RE1LB---1LF1RE1LA0LF`; D1 unassigned. Rather than extrapolate the observed doubling times, use a larger closed language.

Normal A configurations: L belongs to (000|100)*(epsilon|1), R=1^(3n+1) 000 U for arbitrary n>=0 and arbitrary finite U. Both lists are nearest-first, L includes the scanned cell. The blank entry at t=20 is A([],1000001), n=0,U=001.

- If L=1 or 100X, three transitions pop that terminal one or the 100 packet, respectively, and prepend 111 to R. This preserves the right exponent modulo three.
- Otherwise L=[] or 000X. Set T=L.tail, which is [] or 00X. The first move is B(11T,1^(3n)000U). Each B1 turns the next 1 into 0 until reaching B(1Z,000U), Z=0^(3n)1T.
- Six exact transitions from B(1Z,000U) reach E(head0(U) 0 11 0 Z,tail(U)); head0 defaults to 0.
- E scans the initial 1-run of U (length j), moves into F on first zero, and F clears those j ones by moving left. The zero guard permits F0, giving A(11 0 Z,1 0^j 1 V), where V is the suffix after the first zero (or empty).
- Write S=0^j1V. Four transitions from A(11 0 Z,1S) give E(head0(S) 1110Z,tail(S)). Scan initial 1s of S (length i), enter F, clear those i ones, then clear the additional 111 and cross the zero guard in four transitions. This returns A(Z,1 000 0^i 1 W) for the residual W.
- Z=0^(3n)1T lies in the same left language, because T is empty or 00X. The new right exponent is 1 and has the required three zeros. All segments have positive cost and contain only defined moves.

Induction on finite E scan words and F/B sweeps proves the kernels for arbitrary sizes, so this is a true all-time nonhalting proof of all 25 compatible completions, not a bound on the run time.

[Lean candidate](Raw30ZeroREOneLF59.lean) theorem `BB6.Agent32Raw30ZeroREOneLF59.never`, pending original kernel acceptance. Finite kernels and entry tested independently in JavaScript. No parent Cover claimed.
