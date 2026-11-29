# D122 triple-cell counter (Agent 29, 2026-11-29)

Status: exact paper-level symbolic recurrence with Lean source draft; not kernel-compiled. Not a whole D122 Cover or global frontier reduction. Membership in the archived residual set and novelty relative to its full bank remain unverified.

Partial machine: `1RB1LC_1RC1RF_0RD1LD_0LD1RE_0RF0RE_1LA---`. F1 is the sole hole; all 25 completions avoid it. Found in a focused exploratory E0=0RF search, not an exhaustive census.

Write enc(xs) for the LSB-first list of bits with each bit repeated three times. In the original Z0 convention, let D(k,xs) have state D, left list (000)^k11, and right list enc(xs). E(k,xs) has state E, left list formed by prepending the head of enc(xs) (default 0) to the same left list, right list its tail.

Blank entry: D(0,[1]) in 13 steps. Direct transition expansion gives these exact rules for arbitrary finite xs and natural k:

- D(0,xs) -> E(0,xs), 1 step.
- E(k,1::xs) -> E(k+1,xs), 3 steps.
- E(k,0::xs) -> D(k,1::xs), 7 steps.
- E(k,[]) -> D(k,[1]), 7 steps.
- D(k+1,xs) -> D(k,0::xs), 3 steps.

Induction on k gives the reset; induction on xs gives the carry-return. Therefore D(0,xs) -> D(0,increment(xs)) in 8+6*c steps where c is the initial run of ones. Iterating gives an infinite orbit without F1. For j>=0 the first return with numerical value 2^j occurs at 14*2^j-1 steps. This is independent of the F1 instruction.

Reproduce finite cross-check: node replay.cjs (18,907 cases plus exact entry). The mathematical argument is the unbounded induction, not those finite checks. Lean source: ../agent29-raw36/Raw36D122TripleCounter.lean. The existing semantic generator supports the optional manual-extra row if the exact key is in its residual set; do not inject if already covered or absent.

The archived D122 census is run 46122807180, artifact 15254597601, SHA256 dc9b58c67c17f8531d73a770748995a92e203f2710c5d0e1ce1f0e5f328563f4. Local shell and Python could not start, so archive inspection and Lean compilation remain pending.
