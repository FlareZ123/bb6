# Raw133: unconditional A1=1RB six-hole Cover

**Status: original-source Lean 4.36.0-rc2 accepted.** The exact labelled cylinder is
`1RB1RB1RC---0RD---1LE---0LA---------` (E0=0LA, A1=1RB).
The unconditional theorem is `BB6.Agent10Raw133A19.cover : Cover (WeightedBound 1000000) parent`.
All 25^6 = 244,140,625 labelled completions are covered. This is a weighted halting upper bound, not a claim that the bound is sharp.

The first undefined transition is C1 at ordinary step 7. The source proof explicitly identifies every one of the 24 ordinary child tables by `tableOK_sound`, consumes their certified Covers and uses the first-hole halting bound for the halt choice. The complete finite classification uses cut-tree splits, exact cycles, state and last-hole closures, and FAR certificates. Baseline discovery left 42 literal residuals; block-run/phase automata discharged all 42. The grouped Lean source gate checks the certificates and receiver rather than trusting the discovery search.

- Source commit: [00749b7](https://github.com/FlareZ123/bb6/commit/00749b7d3f9fab8af88796dc611206b52d6a145a).
- Successful proof run: [47859958136](https://github.com/FlareZ123/bb6/actions/runs/47859958136).
- Accepted parent artifact: 16079566159, SHA-256 `b04e1a1bddb6b036a37bfc11a88f277b331c64d43987100faeaeb957f24e092b`.
- [Receiving source](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133A19.lean) and [frozen recipe](../im-results/agent30-raw133-0la-neighbor/ancestor6-recipes/a19/README.md).
- Independently of this cylinder, Agent30 has accepted A1=0LF at 2^280. These are disjoint children of the original E0=0LA seven-hole table.

The seven-hole parent still has outstanding six-hole obligations. No full Raw133 Cover, global frontier decrement, or exact BB(6) conclusion is claimed.
