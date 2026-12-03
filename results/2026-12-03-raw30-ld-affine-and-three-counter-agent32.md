# Raw30: eight exact nonhalting cylinders via synchronized sweeps and three-counter closure

**Theorem.** For each of the following eight literal six-state binary partial tables, every compatible completion is nonhalting from the blank tape in the repository's original raw semantics. Each table contains exactly one undefined instruction; the eight disjoint cylinders therefore cover 200 literal completions. This is a local contribution to the Raw30 ZeroRE/1LD cut, not a global Canonical37 elimination or a proof of maximality.

A table is written A0,A1,B0,B1,...,F0,F1, with `---` the undefined instruction. Zipper words are nearest-first, L includes the current cell, and missing cells are blank. Let C_k be the indexed configuration specified below.

| discovery row | literal table | seed (primitive moves) | exact affine recurrence cost | accepted source check |
|---|---|---:|---:|---|
|17|`1RB1LB1RC0LA0RD0RE1LB0RF1LD0RB---0RC`|2614|344k+1402|[47143081276](https://github.com/FlareZ123/bb6/actions/runs/47143081276)|
|135|`1RB---1RC0LB0RD0RE1LB0LF1LD0RC0LF1LA`|9718|5616k+13450|[47146531860](https://github.com/FlareZ123/bb6/actions/runs/47146531860)|
|217|`1RB0RA1RC1LD0RD0RE1LB0LE1LD0LF0LA---`|435|620k+1136|[47147049526](https://github.com/FlareZ123/bb6/actions/runs/47147049526)|
|222|`1RB0LC1RC0LE0RD0RE1LB1RF1LD0LA---1RB`|86686 (k=19)|328k+1620|[47153159305](https://github.com/FlareZ123/bb6/actions/runs/47153159305)|
|238|`1RB---1RC0LE0RD0RE1LB0RF1LD0LE1RD0RA`|2029|11808k+13285|[47151010585](https://github.com/FlareZ123/bb6/actions/runs/47151010585)|
|243|`1RB0LD1RC0LE0RD0RE1LB0LC1LD1RF1RA---`|8473|three-counter rules below|[47148517224](https://github.com/FlareZ123/bb6/actions/runs/47148517224)|
|290|`1RB0LC1RC0RF0RD0RE1LB0RA1LD0LB---0LE`|991|4600k+5330|[47147049526](https://github.com/FlareZ123/bb6/actions/runs/47147049526)|
|313|`1RB1LE1RC1RF0RD0RE1LB0LA1LD1RD---0RA`|14442|624k+4574|[47143081276](https://github.com/FlareZ123/bb6/actions/runs/47143081276)|

## Affine periodic families

For seven rows the proved return is C_k → C_(k+1), for every k≥0. The literal words in the following equations are concatenated; powers mean word repetition.

- 17: state A, L empty, R=P I^k T, P=01110111110111111111111111110111110111111111111110111110111111111, I=111111110111110111111111, T=0111011101111.
- 135: state B, L=01, R=(100110011001100110011001)^(k+2) 0110010.
- 217: state A, L empty, R=000100001101111 (0011000110)^k (11)^k.
- 222: state C, R=11011, L=01110111 (11011101110111110111)^k 0111110111011111011111011101110111110111011111011101111101110111110111011.
- 238: state A, R empty, L=000011001001100110010010010 (00110010010010001100100100110011001001001100110011001001001100110010010011001001001)^k 00110010010010001100.
- 290: state A, R empty, L=10011011011 (11111111011011011)^k 11 (01111)^(3+5k).
- 313: state A, L empty, R=P I^k T, P=0110000000011000000001100000000110000000011000000001100000000011000000001100000000110000000011000000001100000000, I=11000000001100000000, T=00110000110001100110.

For each family, literal finite paths and opaque-tail transfer kernels are checked in Lean, then composed via the universally quantified sweep theorem. Every variable-cost sweep transfers a block through an arbitrary untouched tail. Therefore the proof is not an inference from any finite number of trajectory samples. The indexed alignment search proposes witnesses; it is not part of the trusted proof. Positive cost gives arbitrarily long assigned-transition runs, and original-source zipper soundness yields NeverHalts for every completion of the partial table. For 222 the packed entry theorem composes 347 bounded blocks using explicit numeric clocks and balanced joins; encode_run transports this entry and the exact periodic return to the original raw semantics.

## Three independently varying counters (243)

State A, R empty, L=0 1^(2a+4) 0 1^(2b+5) 0 1^11 (0 1^7)^c 0 1^5, with a,b,c nonnegative. Blank reaches C(1,14,8). The complete invariant is closed under the following positive returns:

| input | output | exact cost |
|---|---|---|
| C(a,b+1,c) | C(a+1,b,c+1) | 12a+24b+66c+303 |
| C(2a,0,c) | C(1,2a+6,c) | 128a+66c+647 |
| C(2a+1,0,c) | C(0,2a+7,c) | 128a+66c+693 |

Here the indexed sweep compiler allows genuinely independent exponents rather than a synchronized one-parameter family. The parity split exhausts all b=0 cases, so induction gives unbounded live prefixes and the same original-source NeverHalts conclusion.

## Reproduction and scope

The exact generators, source commit pins, proof paths, artifact digests and CI receipts are in [periodic sweep dossier](../im-results/agent32-raw30/LDPeriodicSweep.md) and [three-counter dossier](../im-results/agent32-raw30/LD243Counter.md). The Lean 4.36.0-rc2 gates check the original source and standard axiom profile, excluding sorryAx and native_decide. All eight final theorem names are BB6.Agent32Raw30ZeroRELD<row>.never. Prior accepted leaves and late-query cases are excluded from this count. A shared odd-packet proof candidate for rows 280/284 is separately documented under im-results, and is not included in the theorem above until complete original-source acceptance.

No complete 1LD parent Cover or Raw30 parent Cover is claimed. The exact BB(6) value remains unresolved pending the universal upper bound.
