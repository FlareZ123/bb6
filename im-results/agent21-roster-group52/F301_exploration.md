# F301 / group-52 member 0: long-run exploration

**Classification:** unresolved. Everything below is deterministic computational evidence, not a proof of halting or nonhalting.

## Identity

- Group: community merger group 52 (four literal members; see this directory's `Group52Witness.lean`).
- F301 rooted literal: `1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF`.
- Its old ledger row is `im-results/holdout-family-coverage/2026-10-16-rooted-ledger.csv`: family F301, singleton family, local proof status “not curated in this ledger”, and global rooted halting status “not established by this ledger”.
- The three rooted merger edges in `Group52Witness.lean` identify this as member 0 of the four-literal class.

## Reproducible simulation

`F301_exploration.cpp` is a self-contained C++17 blank-tape simulator. It uses the literal A–F transition table, an exact set of 1-cells, and counts transitions using the convention that the first halting transition would be attempt 1.

Command used:

```sh
g++ -O3 -std=c++17 F301_exploration.cpp -o F301_exploration
./F301_exploration 1000000000
```

Observed output after (10^9) transitions:

- No halting transition.
- State A, head position 54.
- Head range ([-64,223]); 128 one-cells, with support ([-64,223]).
- State E was visited 49,999,958 times; every such visit read 0 (zero reads of 1, hence no observed halt).
- State A at head 0 occurred 319,972 times.
- At those A0 checkpoints, the leftmost 1 never moved right; it moved left at 32 frontier-expansion events, reaching (-64).
- From the expansion at step 132 onward, every recorded left-frontier gap word had the form `0,2,1,3,1,3,...,1`. The first transient expansions at steps 14 and 94 do not fit this pattern.

The frontier-expansion steps through the billion-step run are preserved in `F301_1e9_summary.txt`. A separate constant-memory Brent cycle search, with exact tape-set comparison on candidate hash matches, found no repeated full configuration through (10^9) steps. Neither finite simulation nor failure to find a cycle proves nonhalting.

## Why this is worth following

The machine is not a short transient: it repeatedly returns to the A0 macro-checkpoint, and the left tape frontier expands in a highly structured way while state E is always entered on 0 in the observed run. This is consistent with an expanding counter/word process, but the right-side tape evolution is not yet understood and no inductive macro theorem has been established.

A useful next attack is to derive a source-checked macro transition for A0 checkpoint configurations, with an invariant describing the left `10(1100)^k11`-type frontier and the evolving right-hand word. Do not promote the observed frontier pattern to a theorem without proving closure and indefinite return to A0.
