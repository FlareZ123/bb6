# Quadratic-growth nonhalting theorem for a one-hole six-state table

## Statement

Consider the partial six-state, two-symbol transition table

`1RB0RA_1RC0LE_0RD0LA_1LD0LB_1LF1RD_0RA---`.

The only undefined instruction is F1. Every one of its 25 possible completions (including a halting completion) is nonhalting from the blank tape. Equivalently, for every natural number (B), the original-source Lean theorem proves `Cover (WeightedBound B) p`.

The source module is [`Raw420LERun15760Growth.lean`](../im-results/agent32-raw42/Raw420LERun15760Growth.lean). Its author labels this table as the Raw42 / 0LE / Run15760 leaf, and the frozen generated Run15760 source carries the identical table string. The g0p2 partition was already source-accepted independently in [CI 46158197180](https://github.com/FlareZ123/bb6/actions/runs/46158197180), artifact 15268979830. This recurrence is an independent mathematical proof for the explicit table; it does not add another split-root count or replace the accepted partition artifact. A separate Lean table-equality bridge has not been produced.

## Explicit recurrence

Let

[
A_n = langle 4, [0], [0,0,1,1,1],(11)^n,[0,1,1]angle,
]

[
B_n = langle 4, [0,0], [0,0],(10)^{n+1},[1,1,1,1]angle.
]

Here the left and right lists are the finite portions of the two-sided tape used by the Lean configuration type; (0,1) denote blank and filled symbols.

The checked transfer lemmas establish:

- Blank start reaches (A_0) after 83 steps.
- (A_n) reaches (B_n) in exactly (10n+28) steps.
- (B_n) reaches (A_{n+1}) in exactly (16n+59) steps.

Thus

[
A_n longrightarrow A_{n+1}
quad	ext{in exactly}quad 26n+87	ext{ steps}.
]

The time to reach (A_n) is therefore

[
83+sum_{k=0}^{n-1}(26k+87)=13n^2+74n+83.
]

This gives an unbounded sequence of actual configurations along every compatible completion. The recurrence's fixed phases are proved by reduction, and the repeated-block transfers are proved for arbitrary untouched left and right tails using the existing `SweepPumping` induction. The undefined F1 instruction is never queried along this run.

## Verification

Original-source CI [46180904130](https://github.com/FlareZ123/bb6/actions/runs/46180904130) compiled the complete 53-module dependency closure using Lean 4.36.0-rc2 and passed the printed-theorem axiom audit.

- `BB6.Agent32Raw42Run15760Growth.never`: `[propext, Quot.sound]`.
- `BB6.Agent32Raw42Run15760Growth.cover`: `[propext, Classical.choice, Quot.sound]`.

No `sorryAx` or `native_decide` occurs in the accepted theorem dependencies. The namespace-only repair that exposed the weighted Cover adapter is commit `88a40b4307d6dcfacac8bc6ba773828aa458d8f0`.

## Scope and next integration step

This is a complete nonhalting theorem for the explicit one-hole table above, not a claim about the entire Raw42 parent. To count it inside the 0LE exact split, first prove that the generated frozen `Raw420LERun15760` partial table is definitionally equal to this `p), then replace that expensive leaf certificate in g0p2 and rerun the original-source exact-union check. The complete 0LE child and Raw42 parent remain open.
