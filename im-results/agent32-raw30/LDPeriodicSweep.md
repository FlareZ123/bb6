# Two affine sweep returns for Raw30/ZeroRE/1LD

**Status:** exact symbolic witness construction completed in executable JavaScript, pending original-source Lean check. No full 1LD or Raw30 Cover and no global roster decrement.

Use the source-pinned literal tables below, with A-state and empty left/current zipper word. Let R=P I^k T (nearest cell first), k≥0. Both satisfy the all-parameter candidate return A([],P I^k T) → A([],P I^(k+1) T), using only assigned instructions. The first visit is from the blank source machine.

| Discovery row | table | seed time | affine epoch cost |
|---|---|---:|---:|
|17|1RB1LB1RC0LA0RD0RE1LB0RF1LD0RB---0RC|2614|344k+1402|
|313|1RB1LE1RC1RF0RD0RE1LB0LA1LD1RD---0RA|14442|624k+4574|

## Row 17

P = `01110111110111111111111111110111110111111111111111110111110111111111`, I = `111111110111110111111111`, T = `0111011101111`.

## Row 313

P = `0110000000011000000001100000000110000000011000000001100000000110000000011000000001100000000110000000011000000001100000000`, I = `11000000001100000000`, T = `00110000110001100110`.

The first four independently replayed return costs are 1402,1746,2090,2434 (17) and 4574,5198,5822,6446 (313). Those samples alone do not prove the recurrence. The symbolic path generator [LDPeriodicSweep.js](LDPeriodicSweep.js) constructs the actual arbitrary-tail proof kernels: 4 sweeps with costs 36,136,36,136 for row 17 and 8 sweeps with costs 72,84,72,84,72,84,72,84 for row 313, plus fixed steps and tape reframings. Each single step, sweep and reframe is aligned against k=0 and k=1; the exported Lean statements use `Agent46AutoPump` soundness to establish them for every k. Each seed is split into at most 80 literal transitions per equality. A positive epoch implies nonhalting for every completion of the F0 hole, once the exact original-source Lean proof is accepted.

Generate with `node LDPeriodicSweep.js /tmp/Raw30ZeroRELD17.lean 17` or row 313 and split with `node split_ld_periodic.js /tmp 17`. The two theorem targets are `BB6.Agent32Raw30ZeroRELD17.never` and `BB6.Agent32Raw30ZeroRELD313.never`. Both modules need the pinned coverage base, SweepPumping and Agent46AutoPump. Do not treat successful JS generation as kernel acceptance.
