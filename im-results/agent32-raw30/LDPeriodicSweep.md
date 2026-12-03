# Affine sweep returns for Raw30/ZeroRE/1LD

**Status:** rows 17 and 313 are original-source Lean accepted, with standard axiom profile, in [run 47143081276](https://github.com/FlareZ123/bb6/actions/runs/47143081276), source `60dbf2ded17eb83b2e6fe7ef4c576ccd0078605d`. Rows 135, 217 and 290 are likewise original-source Lean accepted, via runs 47146531860 and 47147049526, respectively. No full 1LD or Raw30 Cover and no global roster decrement.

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

These two cover 50 disjoint literal completions; neither is a global representative removal.

## Row 135: eighteen-sweep return

Exact table `1RB---1RC0LB0RD0RE1LB0LF1LD0RC0LF1LA` (A1 hole). Let `I=100110011001100110011001`, `R_k=I^(k+2) 0110010`, and `C_k=B(01,R_k)`. Blank reaches C_0 at 9718 primitive steps. The candidate exact return C_k → C_(k+1) costs **5616k+13450**: nine 552-step sweep kernels alternate with nine 72-step sweep kernels, plus fixed steps and tape reframings. The variable kernels are independently checked by opaque-tail primitive replay in the discovery generator. The improved indexed algorithm finds the entire 13450+5616k symbolic path without the earlier unproductive exhaustive sweep search. The blank prefix is chunked into at most 80 literal steps per theorem. The generated Lean theorem is `BB6.Agent32Raw30ZeroRELD135.never`; run the same split generator with row 135. The source gate accepted the exact table and theorem in [run 47146531860](https://github.com/FlareZ123/bb6/actions/runs/47146531860), source `31aa0e43a61701b676acad708d99bd7a923d23bd`. Do not rerun accepted rows.

## Two additional synchronized two-period families

**Row 217**, literal `1RB0RA1RC1LD0RD0RE1LB0LE1LD0LF0LA---`, F1 hole. Blank reaches A([],R_0) at 435. Put `R_k = 000100001101111 (0011000110)^k (11)^k`. Exact candidate return A([],R_k) → A([],R_(k+1)) costs **620k+1136**. Each pair of phases uses sweep costs 106,6,48,150, repeated twice. First raw clocks: 1136,1756,2376,2996. The invariant synchronizes two independent variable blocks; no hidden induction assumption that either exponent alone determines the state.

**Row 290**, literal `1RB0LC1RC0RF0RD0RE1LB0RA1LD0LB---0LE`, F0 hole. Blank reaches A(L_0,[]) at 991. Put `L_k = 10011011011 (11111111011011011)^k 11 (01111)^(3+5k)`. Exact candidate return A(L_k,[]) → A(L_(k+1),[]) costs **4600k+5330**. Ten cycles of four opaque-tail kernels (133,185,75,67) account for every variable-cost sweep. Actual endpoint counts at 991,6321,16251 match the first two epochs. The indexed multi-period symbolic alignment provides the full parametric witness rather than inferring a formula from those counts.

Both generated proof targets (`BB6.Agent32Raw30ZeroRELD217.never`, `BB6.Agent32Raw30ZeroRELD290.never`) are original-source Lean accepted in [run 47147049526](https://github.com/FlareZ123/bb6/actions/runs/47147049526), source `95d65f67e6416f3d91753e887bea5db5c13f296b`. Use the existing manual `ZeroRELDPeriodic` gate with `periodic_rows=[217,290]` and the exact source pin. No rediscovery of previously accepted leaves is required. The five rows together account for 125 local literal completions as all five modules have passed.

## Additional exact source receipts

| row | artifact | SHA-256 |
|---|---:|---|
|135|15747761002|0f1226b887769cf61eb58ddee7955d7f76f04a959b7e733532bf0549e2b14acb|
|217|15747836314|81376588b9911bdab81d8e9f2efd47e8a5b8cde88860f2a0bbbc435bb7d1d74b|
|290|15746941807|0ccb986e4f3be8d0e6be2442d11e1c398f8b5b500d45697ccda5a9eee8575108|

**Total:** five disjoint one-hole cylinders, 125 literal completions. All original-source gate checks enforce the standard axiom profile and reject `sorryAx` and `native_decide`. Parent integration is separate.

## Row 222 and row 238 — accepted exact return proofs

Row 222 literal `1RB0LC1RC0LE0RD0RE1LB1RF1LD0LA---1RB`, F0 hole. With C-state, R=11011 and L=P I^k T using the exact literal words in the generator, the recurrence adds one I at cost 328k+1620 for every k≥0. Four variable-cost sweeps 106,58,106,58 suffice. Blank reaches k=19 at 86686; the compact packed seed checker preserves only encoded tape data, which is sufficient because `encode0_run` maps the exact growth theorem to the packed semantics, then the original source `encode_run` and `zrun_sound` transport arbitrary live prefixes to raw machine semantics. Original-source acceptance [47153159305](https://github.com/FlareZ123/bb6/actions/runs/47153159305), source `038808edf88c211d4f3c112192fb428f03da4f92`; artifact 15749943649 ZIP SHA-256 `7b2cdc8374c3f08c1a5a1777189ed00b942d7de828242304104eb12299f73eae`. Explicit numeric clocks at balanced packed joins resolved elaboration recursion-depth failures.

Row 238 literal `1RB---1RC0LE0RD0RE1LB0RF1LD0LE1RD0RA`, A1 hole. Blank reaches A(L,[]) at 2029 where L=P T. Use P=`000011001001100110010010010`, I=`00110010010010001100100100110011001001001100110011001001001100110010010011001001001` (83 cells), T=`00110010010010001100`. The exact three-phase return adds one I in **11808k+13285** moves. The symbolic path contains 24 repetitions of the 157/335-step sweep pair (48 sweeps); the remaining fixed parts sum to 13285. This is a true arbitrary-tail proof candidate, not extrapolation from sample clocks. Original-source acceptance [47151010585](https://github.com/FlareZ123/bb6/actions/runs/47151010585), source `da52a9bcd31437fa0148810088720742bb15a901`; artifact 15749705502 ZIP SHA-256 `e09a296f0d72d7700ea530c25a3776c8fbefb1124baae7d1ccacd0256086b6c0`.

**Updated total:** seven accepted periodic-family cylinders, 175 disjoint local literal completions. Row 243 adds another 25 through a separate three-counter invariant. The original source-acceptance runs, not candidate search, are the evidence.
