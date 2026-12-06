# A1-hole residual: exact two-stack run-token reduction

Target `1RB---_1RC1RE_0RD1LD_0LD1LE_1RF0LE_0RC0RA`, one of the last two D116 manual-bank keys. The complete guarded macro semantics and conditional blank-root nonhalting bridge are **original-source Lean accepted** in [run 47702876623](https://github.com/FlareZ123/bb6/actions/runs/47702876623) on `a3b948837bd89492cb3cd7bdc6064655eab92a2a`. See [D116A1RunTokens.lean](D116A1RunTokens.lean), especially `Step`, `step_sound` and `conditional_never`. This is not yet a nonhalting certificate or a Cover.

## Representation and complete local rules

The physical A section has current cell and next cell to the left zero, followed by a finite sequence of positive one-runs separated by single zeros. The E section has a left sequence of the same runs, with no initial two zeros. Trailing zero cells are implicit. Encode the left run lengths nearest-first as a list, and write its reverse to the left of the section marker. In A, the right stack encodes a finite sequence of ones with intervening zeros: if the right word is `0^g0 1 0^g1 1 ...`, encode it as `(g0+1,g1,...)`. Thus the first token is positive (leading zeros plus one), and all subsequent tokens are nonnegative (exact intervening zero counts). An empty right list represents the all-zero ray. In E the right word is `10` followed by the same encoded word. A leading token of zero is not a valid section; it corresponds to the failure guard in the A-to-A rules below. The end markers absorb any implicit trailing zeros.

Write #/$ for left/right ends; x denotes a positive left token, y a positive right token or $, and b>=4. The following rewrite system is obtained by simulating each finite primitive window with opaque tails, and sweeping a run of ones/zeros:
```
A 3 y     -> 3 A y
A 1 1 y   -> 3 A y
A 1 3 y   -> 3 1 A y
x A 1 2   -> (x+1) 1 A 1
x A 1 b   -> (x+1) 1 A (b-1)
x A 1 $   -> (x+1) 1 A $
A 2       -> E 1 0
A b       -> E 1 (b-2)
A $       -> E 1 $
A 1 0 z   -> E (z+3)    (z>=0)
A 1 0 $   -> E $
x E       -> E x        (x!=2)
x 2 E     -> (x+1) 1 A
# 2 E     -> # 1 1 A
# E       -> # 1 A
```
In the three rules with x A 1, use # 1 1 in place of (x+1) 1 when x is #. The only A-to-A failure guards are A 3 0, A 1 1 0, A 1 3 0: a primitive return scans a one in A, i.e. the unassigned row. Blank initial word is # A $.

## Primitive prefix calculation

At A with left `00 L`, the eight disjoint right-prefix windows are:
- 001 (6 moves) and 101 (4 moves): A with new left `b01110 L` and remaining right tail, where b is the next bit.
- 10001 (8 moves): A with left `b0101110 L` and remaining right tail.
- 1001 (15 moves): A with left `00101 L` and right `1 T`.
- 10000 (17 moves): A with left `00101 L` and right `00 T`.
- 000 (12 moves): E with left L and right `10100 T`.
- 01 (10 moves): E with left L and right `1011 T`.
- 11 (12 moves): E with left L and right `1000 T`.

At E the leading left run is swept; run length 2 is the exceptional return to A, while other positive lengths transfer a token to the right. Empty left returns to A and creates a single one-run. Each rule corresponds to positive primitive time. The Lean module proves these windows with arbitrary untouched tails, all 15 guarded token steps with positive primitive cost, pointwise zero-padding transport for every `run0` prefix, the exact blank seed, and `conditional_never`: any inductive token predicate containing the seed and admitting a successor at each member gives universal `NeverHalts` for every compatible completion. The only missing premise is such an inductive predicate.

## Evidence boundary

An independent primitive simulator was run for 100,000 moves from blank; the exact macro evaluator (on run lengths and raw zero-gap counts) matched **all 4,778 consecutive A-return pairs**. No unassigned row occurred in that finite run. A separate 200,000-token-step replay found no bad pattern. Neither observation establishes all-time safety. Finite prefix, factor, and capped local-window overapproximations admit spurious bad configurations. The capped two-sided DFA synthesis at token cap 7 returned UNSAT for (left,right) sizes (2,3), (3,3), (3,4), (4,4), (4,5); (5,5) timed out. These are restrictions of an abstraction, not impossibility results for the actual machine. A global regular or pushdown invariant is needed.

This reduction is intended to eliminate the primitive sweep cost from the invariant search, not to change the D116 bank count. The other residual remains independent.

## Whole-phase reduction (Agent 7, Dec 6)

The remaining question has been narrowed further in [D116A1Phases.lean](D116A1Phases.lean): with a positive left stack and the inductive right language AOK, a complete A-phase reaches E with positive left stack and nonzero-or-empty right head; every such E-section reaches A with positive left stack and nonzero-or-empty right head. Both sweeps use positive primitive paths. [D116A1PhaseLanguage.lean](D116A1PhaseLanguage.lean) proves AOK equivalent to a two-live-state regular recognizer, with accepting sink and rejecting sink, over token classes 0,1,2,3,4,>=5. In normal state, 0 rejects, 1 enters pending, 3 stays normal, 2 or >=4 accepts the rest. In pending state, 0 or >=5 accepts the rest, 2 stays pending, 1/3/4 return to normal; end-of-word accepts in either live state. Thus the outstanding invariant is precisely a sufficient seed-containing class of A-phase boundaries with positive left stack whose successor phase boundaries still satisfy this regular right language. The original-source phase-round audit [47705985041](https://github.com/FlareZ123/bb6/actions/runs/47705985041) and language-equivalence audit [47706089624](https://github.com/FlareZ123/bb6/actions/runs/47706089624) both succeeded. Neither is an unconditional never theorem.

Exploratory observations (not invariant proofs): in 300k exact token steps, interior right tokens 0/2 always immediately follow 1, any 0 has exactly one preceding 1, and a leading 2 only occurs in A with left top 3. Right factors `2 1 0`, `0 1 0`, `0 1 2`, `2 1 2` and `1 1 0` were absent. This suggests separating the exceptional 1,0 and 1,2 pairs and focusing on their phase boundary predecessors. Simple capped-5 local-factor widening produced spurious bad patterns for windows 4 and 5, so do not equate these observations with a globally closed language. The finite-state AOK recognizer avoids that conflation by checking only one phase, not its iterates.
