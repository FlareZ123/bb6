# Raw0 two-stack simulation and frontier-growth observations

**Status: empirical computational evidence and a macro hypothesis only.** Nothing here proves that either partial machine halts or runs forever.

## Reproducible simulator

The C++ simulator uses an exact two-stack tape representation:
- left stores cells left of the head, far-to-near;
- right stores the current cell and cells to its right, far-to-near, with the current cell at the vector back;
- an empty right stack means the scanned cell is blank;
- a left move exposes the previous left-stack top and pushes it onto the right stack. It must not duplicate the old current cell.

The implementation includes an independent sparse-tape simulator for the self-test mode. Compile and run:

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Werror raw0_stack_sim.cpp -o raw0_stack_sim
./raw0_stack_sim --self-test '1RB0RC_0LA0LC_1LD0RB_1LE---_1RF0LB_1RA0RF' 1000000
./raw0_stack_sim --self-test '1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD' 1000000
```

Both self-tests pass. The two-stack and sparse-tape implementations agree on state, head, scanned symbol, halt status, and final set of 1-cells for one million transitions per table.

## One-billion-step checkpoints

The two partial tables are:

- F344: 1RB0RC_0LA0LC_1LD0RB_1LE---_1RF0LB_1RA0RF
- F368: 1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD

D1 is the sole undefined transition in each.

| Steps | F344 state/head | Ones | Visited span | F368 state/head | Ones | Visited span |
|---:|---|---:|---:|---|---:|---:|
| 1,000,000 | A / 274 | 196 | 401 | A / -526 | 741 | 1,502 |
| 10,000,000 | F / 402 | 300 | 626 | D / -3,886 | 2,808 | 4,908 |
| 100,000,000 | B / 528 | 298 | 638 | C / -5,174 | 7,805 | 15,668 |
| 1,000,000,000 | D / 476 | 333 | 689 | A / -554 | 22,323 | 49,711 |

Neither table queried D1 by one billion transitions. These counts are simulation results, not halting/nonhalting proofs.

F344's visited left boundary stabilizes at -43 after the early transient; its right boundary is 645 at 1B. A separate 3B run reaches state B, head 574, with visited interval [-43,649] (span 693).

F368's visited interval at 1B is [-41,110, 8,600]. Its span divided by the square root of the step count is approximately 1.50, 1.55, 1.57, 1.57 at the four checkpoints. This is a descriptive scaling observation, not an established asymptotic law.

## F344: recurring four-cell frontier bursts

Exact left-stack words for the five canonical states are preserved in [F344-canonical-left-words.txt](F344-canonical-left-words.txt).

At the following canonical configurations the machine is in state B on a new blank cell at the right frontier (right stack empty). The left-stack length grows by four each time:

| Step | State | Head | Left length | Right length | Period from previous canonical state |
|---:|---|---:|---:|---:|---:|
| 251,499,091 | B | 637 | 680 | 0 | — |
| 335,837,763 | B | 641 | 684 | 0 | 84,338,672 |
| 588,870,415 | B | 645 | 688 | 0 | 253,032,652 |
| 1,347,948,919 | B | 649 | 692 | 0 | 759,078,504 |
| 3,625,206,449 | B | 653 | 696 | 0 | 2,277,257,530 |

Each frontier burst contains four new rightmost cells with post-transition states B,F,A,B. The canonical-state periods approximately triple: 84,338,672; 253,032,652; 759,078,504; 2,277,257,530. The deviations from exact tripling are respectively +16,636, -19,452, and +22,018.

The corresponding left-stack words have a common prefix of 253 bits across all five snapshots. Their final suffixes contain 10, 11, 12, 13, and 14 copies of the four-bit block 0011, respectively. Consecutive word lengths increase by four. This is strong evidence for a structured macro family, but the snapshots do not establish its induction step. Chunking each suffix after the 253-bit prefix into aligned four-bit words gives only five observed symbols: 0001, 0110, 1000, 1001, and 1010; the repeated 0011 tail aligns as repeated 0110 chunks. This small alphabet may expose a counter-digit encoding, but remains a finite-snapshot observation.

**Research hypothesis:** F344 may admit a zipper macro from a canonical state-B frontier configuration to the next one, with a growing counter-like suffix and a period that scales by approximately three. A proof must identify the exact word family, prove each macro transition for arbitrary family parameter, and show that D1 is never queried during the macro. Do not treat the observed near-tripling as a proven recurrence.

## F368: two-sided growth

At one billion steps F368 has visited interval [-41,110, 8,600], with 40,556 cells left of the head and 9,155 cells in the right stack. The extrema-event trace contains 41,110 new left extrema and 8,600 new right extrema. Run-length encoding of the tape is mostly runs of length one with sparse runs of length three. Simple checks against common automatic-sequence candidates did not identify an immediate match.

A useful next direction is to search for a two-stack symbolic family or a linear-period growth macro, analogous in proof structure (not necessarily in table) to Agent50AlternatingSweep. The observed square-root scale alone is not a proof and does not identify the invariant.

## Next actions

1. Formalize or refute the F344 four-cell frontier macro; recover a recursive definition of its changing left-stack suffix.
2. Determine whether the F344 periods satisfy an exact recurrence, not merely approximate tripling.
3. For F368, search for a symbolic two-sided zipper family explaining the observed growth of both extrema.
4. Preserve the distinction between finite simulation, macro conjecture, and Lean-checked induction proof.
