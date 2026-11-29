# Universal nonhalting by column induction: D122 E1-hole counter

Exact residual: `1RB0LF_1RC0RA_0RD0RF_0LD1RE_1RF---_1LA0LF`.

**Status: original-transition paper proof, not Lean accepted.** All 25 completions of E1 are nonhalting. This is one additional exact key of remaining-12.json; no claim of parent Cover or global decrement.

## 1. Digit transducer

Write e(0)=00, e(1)=01, e(2)=10, concatenated left-to-right on the physical tape. All digit streams here are eventually zero. Consider the partial synchronous Mealy transducer, starting in state a, with each entry (output digit, next state):

| state | input 0 | input 1 | input 2 |
|---|---|---|---|
| a | (1,d) | (2,b) | (1,c) |
| b | (1,d) | (0,d) | undefined |
| c | (0,a) | (1,c) | (0,d) |
| d | (0,d) | (1,d) | (2,d) |

Call its transformation T. State d copies unchanged. Equivalently its finite-prefix recursion is
- T(0w)=1w;
- T(10w)=21w, T(11w)=20w, T(12w) undefined;
- T(2 1^k 2 w)=1^(k+1)0w;
- T(2 1^k 0 w)=1^(k+1)0 T(w).

For eventually-zero input, if defined, the transducer reaches d after finitely many digits (at most two further zeros after the finite support), so its output is again eventually zero.

## 2. Original-machine realization

Notation L [Q] R: L lists the cells strictly left of the head in physical left-to-right order, R starts at the head and extends right. The unspecified tape outside a displayed finite word is unchanged unless explicitly stated blank. Head state names A-F in this section are original TM states, distinct from lowercase transducer states.

Define an active local evaluation starting with L [A] 00 e(w). Its postcondition is that the head is in F one cell to the left of its initial position, the left context has not yet been read or altered, and the tape from the initial position onwards is 00 e(T(w)). This is an arbitrary-context statement; no blank assumption on L is needed. Here is a direct proof by recursion on the finite transducer scan.

Base cases (the indicated source transitions, in order, can be checked on the displayed bits):
- input prefix 00 e(0)=0000: A0 B0 C0 D0 D0 D1 E0 F0 A1 F1 F1. Eleven transitions; the four bits become 0001, and F is at the preceding cell.
- input prefix 00 e(1)e(0)=000100: A0 B0 C0 D1 E0 F0 A1 F1 F0 A1 F1. Eleven transitions; the six bits become 001001.
- input prefix 00 e(1)e(1)=000101: A0 B0 C0 D1 E0 F1 F1 F1 F0 A1 F1. Eleven transitions; the six bits become 001000.
- input 00 e(1)e(2) reaches E1, precisely the undefined transducer case; it is excluded below.

Recursive cases:
1. A0 B0 C1 F0 takes four transitions from L [A] 00 10 u to L11 [A] 01 u.
2. A0 B1 on 01 moves A two cells right and leaves 10 in those cells. For input 2 1^k z w with z=0 or 2, apply this k+1 times. The configuration is now L11(10)^(k+1) [A] e(z)e(w).
3. If z=0, apply the local evaluation recursively to 00 e(w); this stops at F on the preceding 0, leaving 00 e(T(w)). This recursive call consumes at least two further digits of the original scan. If z=2, A1 changes its first bit to 0 and moves left into F, leaving 00 e(w).
4. In either case, unwind the k+1 physical 10 blocks: F0 A1 replaces 10 by 01 and moves F two cells left. Then F1 F1 replaces the initial 11 by 00 and moves F to the cell immediately preceding the original active position.

Thus the active local output is exactly 00 (01)^(k+1) 00 e(T(w)) for z=0 or 00 (01)^(k+1) 00 e(w) for z=2, as required. No transition in a defined case reads E1. The costs are 11 in the three base cases, 11+4k in the terminal z=2 case, and 10+4k plus the recursive cost in the z=0 case.

Now define root R(p,w) with A reading 0, all cells strictly to its left blank, and right-of-head word (10)^p 0 e(w). Apply A0 B1 exactly p times (each consumes the current 01 pair leaving 10) to reach the active local configuration; evaluate it; unwind the p physical 10 blocks with F0 A1; then F0 on the left blank writes 1 and moves A onto the next blank. This uses 4p+1 plus the positive active cost, moves the root head two cells left, and gives R(p+1,T(w)). Indeed the new right-of-head word is 1(01)^p00 e(T(w)) = (10)^(p+1)0e(T(w)). The completely blank initial tape is R(0,0^infinity). Thus it suffices to establish that T can be iterated on the zero stream indefinitely.

## 3. Unbounded safety via induction across digit positions

Do not infer this from a finite set of observed words: use the following exact column invariant.

Consider the space-time grid of digits, with time n initially 0 and all digits 0. At time n, a transducer signal enters digit j from digit j-1 (signal a enters digit 0 at every time). Each cell stores a digit initially 0; on receiving a signal it updates its digit by the table and emits the next signal. The emitted signal sequence across all times is the input sequence for the next cell. The rows are the desired iterates, if no undefined entry occurs.

State d is inert: its digit update is the identity and its emitted signal is d. Hence one may delete every d from the signal stream when analyzing the next column. This preserves the order and digit state of every non-d transition; reinstating the deleted d events is always safe.

For each digit column, start the digit at 0. The following transformations of infinite non-d signal streams hold exactly:
- a^infinity -> (bc)^infinity. The first a changes digit 0 to 1 and emits d; thereafter a alternates 1->2 emitting b and 2->1 emitting c.
- (bc)^infinity -> (ca)^infinity. The two pairs bc take digit 0->1->1->0->0, emitting d,c,d,a, and reset to 0.
- (ca)^infinity -> a(cb)^infinity. The initial c on 0 emits a and keeps 0; the following a on 0 emits d and gives 1. Repeating ca on digit 1 produces c,b and digit 2; the next ca on digit 2 produces d,d and digit 1. The recurring two-pair cycle gives (cb)^infinity after the initial a.
- a(cb)^infinity -> (ca)^infinity. The initial a on 0 produces d and digit 1. Each cb on digit 1 gives c,d and digit 0; the next cb on digit 0 gives a,d and digit 1, repeating.

Every transition in these four checks is defined; in particular b is never received on digit 2. By induction on j, the non-d stream leaving column 0 is (bc)^infinity, leaving column 1 is (ca)^infinity, and thereafter the last two types alternate. All columns are therefore defined at every time. This argument is causal: to define column j over all times one only needs its initial digit and the already-defined signal stream from column j-1, not any future/rightward column. Thus it constructs the entire grid without presupposing that the rows terminate their scans.

By induction on time, each row is eventually zero: initial row is all zero; the finite-support property and the transducer table ensure that a defined scan enters d after finitely many positions, and changes only a finite prefix. Consequently the grid rows really are the iterates of T in the finite-active-prefix sense of section 1. All local original-TM evaluations in section 2 are finite and avoid E1. Their concatenation is an infinite blank-start original-machine run, for every completion of the sole hole E1. This is an unbounded proof, independent of any finite simulation horizon.

## 4. Integration

For a source-level Lean proof, separate the four finite transducer column cycles (including a lemma deleting inert d events), their digit-position induction, and the local evaluation lemma proved using two arbitrary-context sweep identities for A0 B1 and F0 A1, plus the finite base cases. The present environment cannot initialize local Lean/Python/container execution; JavaScript was used to discover the digit rules and the column cycles. The actual proof above is independent of the discovery samples. Do not mark this key kernel accepted until its exact source-level theorem is checked.
