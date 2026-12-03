# Two affine sweep returns for Raw30/ZeroRE/1LD

**Status:** rows 17 and 313 are original-source Lean accepted, with standard axiom profile, in [run 47143081276](https://github.com/FlareZ123/bb6/actions/runs/47143081276), source `60dbf2ded17eb83b2e6fe7ef4c576ccd0078605d`. Row 135 is a new exact symbolic candidate, not yet kernel accepted. No full 1LD or Raw30 Cover and no global roster decrement.

Use the source-pinned literal tables below, with A-state and empty left/current zipper word. Let R=P I^k T (nearest cell first), k≥0. Both satisfy the all-parameter candidate return A([],P I^k T) → A([],P I^(k+1) T), using only assigned instructions. The first visit is from the blank source machine.

| Discovery row | table | seed time | affine epoch cost |
|---|---|---:|---:|
|17|1RB1LB1RC0LA0RD0RE1LB0RF1LD0RB---0RC|2614|344k+1402|
|313|1RB1LE1RC1RF0RD0RE1LB0LA1LD1RD---0RA|14442|624k+4574|

## Row 17

P = `01110111110111111111111111110111110111111111111111110111110111111111`, I = `111111110111110111111111`, T = `0111011101111`.

## Row 313

P = `0110000000011000000001100000000110000000011000000001100000000110000000011000000001100000000110000000011000000001100000000`, I = `11000000001100000000`, T = `00110000110001100110`.

The first four independently replayed return costs are 1402,1746,2090,2434 (17) and 4574,5198,5822,6446 (313). Those samples alone do not prove the recurrence. The symbolic path generator [LDPeriodicSweep.js](LDPeriodicSweep.js) constructs the actual arbitrary-tail proof kernels: 4 sweeps with costs 36,136,36,136 for row 17 and 8 sweeps with costs 72,84,72,84,72,84,72,84 for row 313, plus fixed steps and tape reframings. Each single step, sweep and reframe is aligned against k=0 and k=1; the exported Lean statements use `Agent46AutoPump` soundness to establish them for every k. Each seed is split into at most 80 literal transitions per equality. A positive epoch implies nonhalting for every completion of the F0 hole, as established by the original-source Lean proof for rows 17 and 313.

Generate with `node LDPeriodicSweep.js /tmp/Raw30ZeroRELD17.lean 17` or row 313 and split with `node split_ld_periodic.js /tmp 17`. The two theorem targets are `BB6.Agent32Raw30ZeroRELD17.never` and `BB6.Agent32Raw30ZeroRELD313.never`. Both modules need the pinned coverage base, SweepPumping and Agent46AutoPump. Do not treat successful JS generation alone as kernel acceptance.

## Accepted exact source receipts

| row | artifact | SHA-256 |
|---|---:|---|
|17|15746150310|07a9183c877468437a54abf9a5aa8d8d40c77c11d5c4c79380454cce63663487|
|313|15744688850|085a571de975c93d31b3e197bd37d7808485b6354f2c89952205399f7dc05b8b|

These cover 50 disjoint literal completions; neither is a global representative removal.

## Row 135: eighteen-sweep return

Exact table `1RB---1RC0LB0RD0RE1LB0LF1LD0RC0LF1LA` (A1 hole). Let `I=100110011001100110011001`, `R_k=I^(k+2) 0110010`, and `C_k=B(01,R_k)`. Blank reaches C_0 at 9718 primitive steps. The candidate exact return C_k → C_(k+1) costs **5616k+13450**: nine 552-step sweep kernels alternate with nine 72-step sweep kernels, plus fixed steps and tape reframings. The variable kernels are independently checked by opaque-tail primitive replay in the discovery generator. The improved indexed algorithm finds the entire 13450+5616k symbolic path without the earlier unproductive exhaustive sweep search. The blank prefix is chunked into at most 80 literal steps per theorem. The generated Lean theorem is `BB6.Agent32Raw30ZeroRELD135.never`; run the same split generator with row 135. The source gate must still accept the exact table and theorem. Do not rerun rows 17/313.
