# Two A1-hole D122 variants: closed nested-stack grammar

**Result (paper proof, 2026-11-29):** both exact partial tables below have an infinite original blank-tape run using only defined transitions. Consequently all 25 completions of A1 in each are nonhalting. This closes two of the keys in `remaining-12.json` at the mathematical level, **not yet at the Lean/whole-parent Cover acceptance level**. They were absent from the 45-row manual bank when this note was written. No global decrement is claimed.

- v=0: `1RB---_1RC0RF_0RD0RA_0LD1RE_1LF1LB_1LB0LF`
- v=1: `1RB---_1RC0RF_0RD0RA_0LD1RE_1LF1RF_1LB0LF`

The only difference is E1. The complete proof below uses a grammar on an unbounded stack of zero-gap records, not a finite orbit extrapolation. The two machines have identical section dynamics, with four extra primitive steps in the E1 branches for v=1.

## Exact section and primitive rules

At D reading a 1, encode the tape to its left (including the current cell, nearest first) by a positive list of unary run lengths L, separated by single zeros; the remainder is blank. Encode the right tape, nearest first, by a list R of nonnegative zero-gap lengths, each followed by a 1; the remainder is blank. Thus L=[2,1,3] means 11010111 on the left, and R=[0,2] means 1001 on the right. Translation of the head is immaterial. Finite lists specify tapes with implicit blank extension, not a particular representation of trailing explicit zeros.

Let P(X,R) be L=2::X and Q(X,R) be L=1::2::X. Write inc(X) for incrementing the first entry if present, or [1] if X is empty. Let dec(R) decrement its first entry if present (only used when positive), and leave [] unchanged. In all rules below every run count is positive; all right-gap entries except possibly the first are positive.

Blank A reaches D1 with L=[2],R=[] after 5 steps (A0,B0,C0,D0,D0). After 15 more steps this becomes P([2,1],[]). Exact rules thereafter:

| Input | Output | Primitive cost |
|---|---|---:|
| P(b::X,R), b>=2, R=[] or first>=2 | P(inc(X), b::dec(R)) | 12+3b |
| P(1::X,R), R=[] or first>=2 | Q(inc(X),dec(R)) | 13 |
| Q(X,R), X nonempty, first R=c>=1 | Q(inc(X),dec(R)) | 15 |
| Q(X,0::d::S), X nonempty, d>=3 | P(3::X,(d-1)::S) | 12+4v |
| Q(X,0::2::S), X nonempty | Q(3::X,S) | 10+4v |
| Q(X,[0,1]), X nonempty | P(2::3::X,[]) | 15+4v |

Here :: is list cons, and the last rule assumes the exact terminal right tape. No rules for a nonterminal d=1 are asserted or needed.

### Arbitrary-context derivation

Use coordinates with the D1 head at x=0, right positive. For either P rule, D1 and E0 take two steps, write 1 at x=1, and enter F at x=0. F1 moves left over and erases the two leading ones. At the zero delimiter, the three-transition cycle F0,B1,F1 clears one adjacent left 1, moves the F0 cursor one cell left, and leaves zero to its right. Iteration across all b ones is exact by induction, cost 3b. At the next zero y=-b-3, the remaining fixed transition sequence is F0,B0,C1,A0,B0,C0. It leaves ones at y,y+2,y+3 and zeros at y+1,y+4; D is at y+5. For b>=2, D0 twice reaches y+3, so the new left runs are 2::inc(X), while the right begins with b zeros and the newly written 1 at x=1, then the old right remainder. For b=1, y+5=1 and D already reads the new 1, giving Q(inc(X),dec(R)). The left boundary y may be the first implicit blank if X=[]; its write creates a run of length one. Neither untouched suffix enters the scanned segment. This proves the first two rules including blank right tape.

For Q's counting rule, the identical calculation uses one leading 1 and a second run of two ones. D1,E0,F1, two three-step clearing cycles and the six-step fixed tail total 15. Here y=-4 and D ends at x=1 reading the newly written 1; the next left run increases by one and the leading right zero disappears.

For Q with first gap zero, D1 moves to E1 at x=1. For v=0 the sequence D1,E1,B1,F1 ends at F0 at x=0, having erased cells 0 and 1. For v=1 the sequence D1,E1,F0,B1,F1,F0,B1,F1 gives exactly the same tape/head/state in eight steps; the first F0 at x=2 is legal because d>=1. From F0 at x=0, the next five transitions F0,B0,C1,A0,B0 write ones at -1,1,2 and leave zeros at 0; C is now at x=3. The three cases are:
- d>=3: C0 then D0,D0, reaching x=2. The 1 at -1 joins the two original ones at -2,-3 into a run of three. The residual right gap is d-1.
- d=2: C0 reaches D1 at x=4 immediately, giving left runs 1,2,3 followed by X and right S.
- terminal d=1: C1 clears x=3, then A0,B0,C0,D0,D0 reaches D1 at x=5; the two newly written ones at 4,5 give left runs 2,2,3 followed by X, with blank right tape.

For the initial D1 L=[2],R=[], the first P calculation has b=0 and y=-3. At C at x=1 the symbol is the 1 written by E0, so use C1 rather than C0, then A0,B0,C0,D0,D0. The same coordinates give L=[2,2,1],R=[], cost 15. All listed paths avoid the sole hole A1. In particular the long clearing cycles are universally quantified by their unary length, not unrolled to a chosen cutoff.

## Closed grammar, with no termination assumption

Define right suffix grammar G inductively:
- [1] belongs to G;
- d::S belongs to G if d>=3 and S belongs to G;
- 2::c::S belongs to G if c>=1 and S belongs to G.

Define a left list X to be admissible for Q if X is nonempty, its last element is >=2, and all preceding elements are >=4. Consider two types of section checkpoint:

**P checkpoint:** P(B,[]) with B=[2,b2,...,bm], m>=2, every interior b_i (2<=i<m) >=3, and b_m>=1.

**Q checkpoint:** Q(X,0::S) with X admissible and S in G.

The seed P([2,1],[]) is a P checkpoint.

### Descent identity

For P(B,[]) with B=[b1,...,bm], m>=2, b1>=2 and all other entries positive, repeatedly use the first P rule until the left list becomes [1], then the second P rule and the Q counting rule until the first right gap is zero. This yields exactly
Q([bm+1], 0 :: [b_(m-1),...,b2,b1-1]).
Indeed, each P push after the first has value b_i+1 and decreases the previous top gap by one. The bottom P rule decrements the last pushed gap from bm+1 to bm, creates Q([1],...), then exactly bm counting steps produce Q([bm+1],...). Every first gap during P is >=2, as required. More generally, if P starts with a nonempty R=c::T, c>=2, the formula has an additional suffix (c-1)::T. This identity is also valid for m=1 (then the residual suffix from B itself is empty, and the result is Q([b1],0::(c-1)::T)); the first push is b1, the bottom decrements it to b1-1, and Q counts b1-1. Only the m>=2 case is needed below.

For a P checkpoint b1=2; thus the produced right suffix is a sequence of entries >=3 followed by 1, hence in G. Its Q list is a singleton bm+1>=2. This proves P -> Q in a positive finite number of original transitions.

### Q checkpoint closure

Exhaust the three grammar constructors of S.

1. S=[1]. The terminal rule gives P(2::3::X,[]), a P checkpoint because the old X has preceding entries >=4 and last >=2.
2. S=2::c::T, c>=1, T in G. The d=2 rule gives Q(3::X,c::T); exactly c applications of the counting rule give Q((3+c)::X,0::T). Since 3+c>=4, this is another Q checkpoint.
3. S=d::T, d>=3, T in G. The d>=3 rule gives P(3::X,(d-1)::T). Apply the descent identity (the left list has length >=2). If X=[x1,...,xm], the result is
   Q([xm+1], 0 :: reverse([x1,...,x_(m-1)]) ++ [2,d-2] ++ T).
   This follows by taking B=3::X and initial c=d-1. Every entry in the reversed prefix is >=4, so each is a legitimate single-entry G constructor. The pair [2,d-2] is a legitimate pair because d-2>=1, and T was already in G. The new singleton >=3 is admissible.

Thus each checkpoint has a positive finite extension to another checkpoint. No induction on the *number* of rewrites required to empty the right stack is needed; even an infinite succession of Q checkpoints is a nonhalting trajectory. Iterating closure gives defined original-machine prefixes of arbitrarily many primitive steps from the authentic blank start, for both variants. Any compatible completion agrees on every such transition. Therefore both tables are universally nonhalting.

## Acceptance and scope

This is an original-table paper proof of two exact residuals, not an accepted Lean theorem. The direct simulator and abstract rules were explored in executable JavaScript; a two-million-rule abstract replay reached 11 blank-right P epochs without an unsupported rule. That experiment was only discovery evidence; the closure proof handles unbounded words independently. In particular, merely allowing arbitrary positive right gaps would be false (e.g. Q([1],[0,1,1,1]) in v=0 reaches A1); G excludes that failure. The current local shell and Python execution failed at the runtime boundary (ClientError / TooManyActiveSessionsError), so no Lean compilation was performed. Next acceptance step: implement the six exact rules with arbitrary-tail sweeps, then the descent identity and checkpoint grammar using the existing SweepPumping original source bridge. Register both keys only after that proof is compiled and its transitive axioms audited. Keep all other residual keys and the whole-parent D122 Cover obligation.
