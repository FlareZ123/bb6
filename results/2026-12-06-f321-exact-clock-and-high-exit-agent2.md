# F321: exact boundary clock and high-block exit map

**Status (6 December 2026):** source-kernel checked structural result for the one-hole F321 literal. This is not a blank-root nonhalting proof and does not close the enclosing Raw132 Cover.

The literal is

`1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD`,

with the `A1` transition undefined. The relevant event is therefore the first visit to that undefined-transition gate, not a completed-machine halt.

## 1. Exact blank-tape/source-counter correspondence

Let `CounterReach 1 1 j (D+1) D` denote a source-counter path from the blank-entry seed `(1,1)` to the undefined-`A1` gate `(D+1,D)`. Let `Trace 1 1 t (D+1) D` be the corresponding weighted source trace, where `t` is the accumulated primitive-clock contribution of its High, Far, Equal and Middle blocks.

The Lean development proves both directions:

- A visit of the literal blank-tape run to its undefined transition yields some `D,j` with `CounterReach 1 1 j (D+1) D`.
- Every such source-counter path gives a literal blank-tape run to the undefined transition.

More precisely, the clock bridge identifies the gate time exactly:
`n = 70 + t + haltCost(D)`, where
`haltCost(D) = 6 D^2 + 20 D + 24`.

Thus the unresolved F321 question is exactly a root-reachability question for the source-counter gate, with no uncertainty in the conversion back to primitive Turing-machine steps.

## 2. A cubic primitive-time bound and the remaining cutoff

The weighted source trace is controlled by the potential
`P(a,d) = 2(a+d+5)^3 + 24d^2 + 6(a+5)^2`.
Each source edge of clock weight `k` satisfies
`P(a,d) + 15 k ≤ P(a',d')`.

Consequently, every gate visit at parameter `D` satisfies both
`6 D^2 + 20 D + 95 ≤ n+1`
and
`15(n+1) ≤ U(D)`,
where
`U(D) = 2(2D+7)^3 + 120D^2 + 372D + 715`.

The formal corollary isolates the missing quantifier. If a uniform `L` is proved such that
`CounterReach 1 1 j (D+1) D → D ≤ L`
for every `D,j`, and `U(L) ≤ 15B`, then the literal has a weighted Cover at bound `B`. No such universal terminal-parameter cutoff has been proved here.

## 3. Exact high-block exit coordinate

The new `HighResetMap` and `HighExitSelector` developments sharpen the last-anchor analysis.

For a homogeneous block of `j` High moves from anchor `(R,c)` to `(A,D)`, the existing closed form gives
`D+3 = 2^j(c+3)` and `A+D = R+c+j`.

Put `g = D+1-A`. For a maximal High block (`A ≤ D+1`), the exact exit-gap identity is
`R + g + c + 5 + j = 2^(j+1)(c+3)`.

The first exit is completely classified:

1. **Terminal:** `A=D+1`, so `g=0` and `R+c+5+j=2^(j+1)(c+3)`.
2. **Equal reset:** `A=D`, and the next anchor `2A+4` satisfies `2A+6=2^(j+1)(c+3)`.
3. **Far:** `A<D` and `3A+1≤D`; the next second counter obeys
   `(D-3A)+2^(j+1)(c+3)=3g+3`, with
   `3g≥2^(j+1)(c+3)-2`.
4. **Middle reset:** `A<D<3A+1`; the next anchor `R'=4A+6` obeys
   `R'+4g+2=2^(j+2)(c+3)`, with
   `3g<2^(j+1)(c+3)-2`.

This makes the first post-High branch a one-dimensional gap test and gives an exact reset formula when the exit is Middle. The next phase is explicit too: `(D-A)%2=0 ↔ g%2=1`, so the Middle reset's new phase is `c'=2` exactly when the exit gap is odd. This is a reusable ingredient for a reset-to-reset map; it is not yet an invariant proving that the authentic anchor orbit avoids the terminal case.

The matching Far-block selector is now formalized as well. After `j` Far moves from `(a,d)` to `(A,D)`, the closed form is `A+2=4^j(a+2)` and `A+D=a+d+6j`. At a maximal Far exit the next branch is exactly one of terminal (`A=D+1`), Equal (`A=D`), High (`D+2≤A`), or Middle (`A<D<3A+1`). The reset equations are `2A+4=2·4^j(a+2)` for Equal and `(4A+6)+2=4^(j+1)(a+2)` for Middle. Together the High and Far selectors give complete local branch selectors for alternating homogeneous H/F blocks; the global root-specific reset orbit is still unresolved. The accepted `BlockTrace` equivalence additionally proves that every `HFRun` suffix is equivalent to a finite sequence of nonempty homogeneous High/Far blocks, preserving both source-move count and exact weighted `Trace` clock. This is a compositional representation; the selectors apply when the corresponding block is maximal and do not yet bound the authentic root anchor orbit. `BlockMerge.lean` also proves that adjacent High/High and Far/Far blocks can be concatenated into one block, preserving total move count and weighted clock; this is the first normalization step toward alternating maximal blocks. The accepted `RootBlockTrace.terminal_has_last_anchor_blockTrace` theorem now joins this representation to the root: every root-to-undefined-A1 gate path has a last anchor `(R,c)` with `c∈{1,2}`, and its remaining H/F suffix has an exact weighted block trace and `Trace` from `(R,c)` to `(D+1,D)`. Thus the root path factors into an `AnchorChain` prefix and a clocked H/F suffix, without yet proving that the gate is unreachable or bounding `D`.

## 4. Proof files and reproducibility

- `im-results/agent2-f321-clock/ClockSource.lean`: exact source-gate correspondence, clock bounds, and conditional Cover theorem.
- `im-results/agent2-f321-clock/ClockBridge.lean`, `ClockBulk.lean`, `ClockSharp.lean`, `ClockBound.lean`: literal bridge, block clocks, and potential.
- `im-results/agent2-f321-clock/HighResetMap.lean`: exit-gap, terminal, Middle and Far equations.
- `im-results/agent2-f321-clock/HighExitSelector.lean`: complete four-way first-exit selector after a maximal High block.
- `im-results/agent2-f321-clock/FarExitSelector.lean`: complete four-way first-exit selector after a maximal Far block.
- `im-results/agent2-f321-clock/BlockTrace.lean`: equivalence between the original H/F suffix relation and its exact weighted homogeneous-block representation.
- `im-results/agent2-f321-clock/RootBlockTrace.lean`: root last-anchor decomposition with a weighted H/F block trace for the final suffix.
- `im-results/agent2-f321-clock/BlockMerge.lean`: same-type High/High and Far/Far block concatenation lemmas.
- `im-results/agent2-f321-clock/HighResetPhase.lean`: the Middle reset phase is 2 exactly when the High exit gap is odd.

All eight transitive source closures and printed-theorem axiom audits passed with the standard Lean profile: [ClockSource CI 47617951170](https://github.com/FlareZ123/bb6/actions/runs/47617951170), [HighResetMap CI 47619099947](https://github.com/FlareZ123/bb6/actions/runs/47619099947), [HighExitSelector CI 47619408433](https://github.com/FlareZ123/bb6/actions/runs/47619408433), [FarExitSelector CI 47619593502](https://github.com/FlareZ123/bb6/actions/runs/47619593502), [BlockTrace CI 47621062696](https://github.com/FlareZ123/bb6/actions/runs/47621062696), [RootBlockTrace CI 47621307600](https://github.com/FlareZ123/bb6/actions/runs/47621307600), and [BlockMerge CI 47621540838](https://github.com/FlareZ123/bb6/actions/runs/47621540838), with Middle reset phase parity in [HighResetPhase CI 47621944303](https://github.com/FlareZ123/bb6/actions/runs/47621944303).

## 5. Remaining mathematical problem

The decisive missing step is still root-specific: prove that no anchor actually reached from `(1,1)` satisfies the terminal equation in item 1 of the exit selector, or otherwise obtain a uniform upper bound on its terminal parameter `D`.

The earlier fixed-depth inverse-residue approach cannot settle the authentic long tails: those tails have an all-High inverse prefix of unbounded length. The gap coordinate above is intended to support a nonuniform reset-to-reset invariant that tracks the actual anchor orbit across High, Far and reset blocks. A further existing constraint is `AnchorEpoch.terminal_last_anchor_highCount_phase`: in a terminal suffix, total High count is even for last-anchor phase `c=1` and odd for `c=2`. The weighted block representation retains each High block length; making their sum an explicit index may combine this parity with the new gap selectors. Until such an invariant or cutoff is proved, F321 and the global Canonical37 upper-bound obligation remain open.
