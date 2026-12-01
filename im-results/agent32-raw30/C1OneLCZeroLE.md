# Raw30 / C1=1LC / D1=0LE — complete candidate bank

Agent50, 2026-12-01. Exact root: `1RB---1RC---0RD1LC1LB0LE------------`. Proposed bound 2000. **Candidate-complete, not yet Lean-accepted.** This is a new child of the six-hole residual in [C1OneLC.md](C1OneLC.md); do not change the accepted residual count until its root theorem passes.

Discovery with the existing JS first-hole scanner:

| Category | Count |
|---|---:|
| Total nodes | 316825 |
| Side cycles | 218913 |
| Closed state | 5540 |
| Last-hole leaves | 59631 |
| Split nodes | 13201 |
| Open leaves | 19540 |
| NGram candidates | 18853 |
| Run/block candidates | 675 |
| Exceptional leaves | 12 |

Open holes distribution: 18177 one-hole, 1216 two-hole, 137 three-hole, 9 four-hole, 1 five-hole.

## Exceptional leaves

- `1RB1RF1RC1RA0RD1LC1LB0LE1RA1LA---1LD`: reaches F0 after 558 steps (exact finite simulation; late proof emitted by existing discovery).
- `1RB1RD1RC1RF0RD1LC1LB0LE0RA1LE---1RA`: forward FAR, five-state DFA `00102340133`, explicit NFA masks and kernel-checkable theorem in [Raw30OneLCZeroLEFAR.lean](Raw30OneLCZeroLEFAR.lean).
- Ten aligned-block invariants, starting alignment 0; rows show width, left and right window counts and candidate joint states. All require exact finite closure, not extrapolated simulation.

```text
1RB1LF1RC0RB0RD1LC1LB0LE1LA---1RB1LE 3 1 2 95
1RB1LF1RC0RF0RD1LC1LB0LE1LA---0RB0LD 3 3 4 7569
1RB0RA1RC1RF0RD1LC1LB0LE1RA---0RE0LF 5 3 4 2841
1RB1LA1RC1RF0RD1LC1LB0LE1RA---0RE0LF 4 3 4 932
1RB0RB1RC1RF0RD1LC1LB0LE1RA---0RE0LF 4 3 4 437
1RB0RF1RC1RF0RD1LC1LB0LE1RA---0RE0LF 4 3 4 2629
1RB1RE1RC0RE0RD1LC1LB0LE0RF0LD1RA--- 5 3 3 351
1RB1LE1RC0RB0RD1LC1LB0LE1LF---1RB1LA 3 1 2 95
1RB1LE1RC0RB0RD1LC1LB0LE1LF---0RF1LA 3 1 2 95
1RB1LA1RC1RE0RD1LC1LB0LE1RF0LD0RA--- 4 3 3 1147
```

The existing [run_oneLB_child.sh](run_oneLB_child.sh) and [check_remaining_blocks.sh](check_remaining_blocks.sh) now select precisely this child and reproduce the bank, compare the actual final hard set against the complete manifest, and construct the original-source proof DAG. No new workflow: dispatch `agent32-raw30-parallel.yml` for `OneLCZeroLE` using an exact source commit.

Candidate reproduction uses `discover_children.js`, `candidate_aligned.js`, and the repository's `agent19-raw40-cut/far_search.js`. JS scanner and finite closure calculations ran in the available runtime; local Lean/Python execution returned ClientError, so the Lean source gate is required. No accepted theorem or global BB(6) value is asserted here.
