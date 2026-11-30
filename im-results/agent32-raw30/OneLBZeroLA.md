# Raw30 / 1LB / 0LA: complete discovery-level classification

Parent: `1RB---1RC0LA0RD1LB1LB---------------`. Six holes, 25^6 = 244140625 literal completions (before canonical quotient).

The exact canonical first-hole search (500-step limit, fresh-state representatives, state closure, translated side cycles) has 189313 nodes: 7889 split, 133576 cycle, 7680 state closure, 37736 last-hole, 2432 initially open. Among the 2432 open leaves, width-at-most-eight bit-window saturation gives 2258 candidates; symmetric run/block DFA saturation gives another 171. The remaining three literal tables are:

| table | result |
|---|---|
| 1RB0LE1RC0LA0RD1LB1LB0RF1RB0LB1RA--- | width 6, initial offset 1, 3 blocks on each exterior stack; 208 abstract configurations |
| 1RB0LE1RC0LA0RD1LB1LB1RE1RF0LC0RA--- | width 9, initial offset 0, 3 blocks on each exterior stack; 1797 abstract configurations |
| 1RB1LE1RC0LA0RD1LB1LB1RF0RB0LE0RC--- | 671 defined steps before F1 query; head 11; 16 ones |

Run `node raw30_zeroLA_macro.js` for the final three. Both macro invariants are constructed and then closure-checked, with no bounded-time extrapolation. They use aligned fixed-width blocks, not bit-level windows or periodic-run compression. The first initial macro exits left after 16 steps in E, writing block 20; the second exits left after 9 steps in C, writing block 8 (least significant bit at the left end). Both partial tables have only the F1 hole.

## Inductive certificate argument

A concrete configuration is the current block and internal head offset/state, with two nearest-first finite exterior block stacks and implicit zero padding. Local macro evaluation ends on crossing a block boundary, reaching a missing transition, or repeating an internal state/offset/block triple. It reads only its own block until exit, so an internal cycle is nonhalting independently of exterior data.

For each exterior stack the certificate stores a finite abstract state, obtained by retaining the nearest three blocks and ignoring leading zero padding at the far end. Each stack has an edge relation (destination abstract state, predecessor abstract state, block). Initially the empty stack is abstract state 0, with (0,0,0) as implicit blank-pop edge. Require that every explicit adjacent stack pair is represented by an edge. The invariant consists of this stack-path property and membership of (state/offset,current block,left abstraction,right abstraction) in the finite configuration set. On each macro exit, the pushed block and old abstraction induce a checked edge to the new abstraction. Every possible pop edge from the opposite stack is checked to lead to a listed configuration. Empty stacks use the blank-pop edge. Thus the invariant is preserved on every exit, and no reachable local macro encounters an unknown transition. Since each macro has positive length, all finite primitive prefixes exist, or an internal loop already witnesses indefinite execution. The proof applies to every completion preserving the assigned rows. The third case has no unknown row except F1; assigning an ordinary move makes the table total, while assigning halt yields the stated finite first-query time.

The JavaScript checker independently enumerates all closure obligations after saturation. Left/right abstract-state counts are 53/51 and 111/318, respectively; corresponding edge counts 53/64 and 132/427. These are finite computer-assisted certificates, **not yet original-source Lean theorem acceptance**. The full parent cut also still requires source replay; do not decrement Canonical37 based on discovery counts.

Next: use existing BlockMacro specialization to width 6 and 9, transport these two-sided stack-path invariants into Frontier.NeverHalts, integrate late F1 query at 671, then replay the full child. This is an actual closure of the final three discovery residuals, rather than a repeat of the existing broad first-hole scan.
