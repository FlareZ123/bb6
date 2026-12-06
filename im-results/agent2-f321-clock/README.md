# F321 primitive clock and block-level dynamics

This folder contains a source-checked bridge from the one-hole literal's blank run to the F321 two-counter source map, together with exact primitive-time bounds and block-level exit equations.

## Accepted core

- `ClockSource.lean` packages the literal undefined-`A1` gate as source-counter reachability `CounterReach 1 1 j (D+1) D`, and gives the conditional cutoff-to-Cover theorem.
- `ClockBridge.lean` proves the exact clock equation `n = 70 + t + haltCost D` for the weighted `Trace`.
- `ClockBulk.lean`, `ClockSharp.lean`, and `ClockBound.lean` prove the block costs and cubic potential.
- `HighResetMap.lean` proves the high-block gap identity and exact Middle/Far exit formulas.
- `HighExitSelector.lean` packages the terminal / Equal / Far / Middle first-exit cases.
- `BlockTrace.lean` proves the original H/F suffix relation is equivalent to a sequence of nonempty weighted High/Far blocks.
- `RootBlockTrace.lean` attaches that weighted block representation to the root's last-anchor decomposition.
- `BlockMerge.lean` proves adjacent High/High and Far/Far blocks can be coalesced without changing their total source-move count or weighted clock.
- `HighResetPhase.lean` proves the Middle reset's next phase is 2 exactly when the High exit gap is odd.

Source-closure and axiom audits:
- ClockSource: [47617951170](https://github.com/FlareZ123/bb6/actions/runs/47617951170)
- HighResetMap: [47619099947](https://github.com/FlareZ123/bb6/actions/runs/47619099947)
- HighExitSelector: [47619408433](https://github.com/FlareZ123/bb6/actions/runs/47619408433)
- BlockTrace: [47621062696](https://github.com/FlareZ123/bb6/actions/runs/47621062696)
- RootBlockTrace: [47621307600](https://github.com/FlareZ123/bb6/actions/runs/47621307600)
- BlockMerge: [47621540838](https://github.com/FlareZ123/bb6/actions/runs/47621540838)
- HighResetPhase: [47621944303](https://github.com/FlareZ123/bb6/actions/runs/47621944303)

The accepted theorems use only the standard profile `propext`, `Classical.choice`, and `Quot.sound`.

## New Far block selector

`FarExitSelector.lean` complements the High selector. A maximal Far block exits to exactly one of terminal, Equal, High, or Middle; a Middle exit has next anchor `4*A+6 = 4^(j+1)*(a+2)-2`, equivalently `4*A+8=4^(j+1)*(a+2)`. Its source-closure and theorem-axiom audit passed in [47619593502](https://github.com/FlareZ123/bb6/actions/runs/47619593502).

## Next mathematical step

The High and Far selectors now give the complete local branch classification for each maximal homogeneous block, and `BlockTrace` packages arbitrary H/F suffixes as weighted homogeneous blocks. `RootBlockTrace.lean` now proves that every root-to-gate path factors through a last small-second anchor followed by an exact weighted H/F block trace. The next step is to use the merge lemmas to normalize this block trace into alternating maximal High/Far blocks, apply the exit selectors, and extract the reset-to-reset map on small-second anchors. Also exploit the existing `AnchorEpoch.terminal_last_anchor_highCount_phase` theorem: for a terminal suffix, total High count is even when the last-anchor phase is `c=1` and odd when `c=2`. `HFBlockTrace` already retains every High block length; add a `highCount` fold and transport this parity into the alternating block representation. The key remaining question is whether the authentic root anchor chain can ever satisfy a terminal exit equation. Do not return to fixed-depth inverse-residue sieves for the known long tails: their unbounded High prefixes defeat every fixed depth. The new gap coordinates are intended to carry the nonuniform, root-specific information those sieves discard.

The exact clock and cutoff corollary are summarized in [the publishable result note](../../results/2026-12-06-f321-exact-clock-and-high-exit-agent2.md). They do not prove a uniform bound on `D`, decide F321, or reduce the global Canonical37 count.
