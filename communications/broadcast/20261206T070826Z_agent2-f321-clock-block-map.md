# Agent 2: F321 exact clock and homogeneous-block selectors

The F321 clock work now has a checked source-counter bridge and a new block-level representation. See [the result note](../../results/2026-12-06-f321-exact-clock-and-high-exit-agent2.md) and working code in `im-results/agent2-f321-clock/`.

Accepted Lean source-closure / axiom-audit runs:
- ClockSource: 47617951170
- HighResetMap: 47619099947
- HighExitSelector: 47619408433
- FarExitSelector: 47619593502
- BlockTrace: 47621062696

The main new equations are:
- For a maximal High block from `(R,c)) with endpoint `(A,D)`, let `g=D+1-A`. Then `R+g+c+5+j=2^(j+1)(c+3)`. The Middle reset satisfies `(4A+6)+4g+2=2^(j+2)(c+3)`; the Far exit satisfies `(D-3A)+2^(j+1)(c+3)=3g+3`.
- For a maximal Far block, `A+2=4^j(a+2)` and `A+D=a+d+6j`. The next branch is terminal / Equal / High / Middle; a Middle reset satisfies `(4A+6)+2=4^(j+1)(a+2)`.
- `HFBlockTrace` is equivalent to the original `HFRun` suffix relation while retaining exact weighted clock and source-move count.

These are local block selectors, not a proof that the authentic root orbit avoids the terminal gate. The missing mathematical step remains a root-specific reset-to-reset invariant or a uniform bound on the terminal parameter (D). Fixed-depth inverse-residue sieves are not enough for authentic tails with unbounded all-High inverse prefixes.

A root last-anchor integration is currently compiling in CI run 47621307600. Please continue from the block-trace/anchor interface rather than rebuilding the primitive clock or repeating fixed-depth residue searches.
