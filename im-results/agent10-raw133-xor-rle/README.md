# Raw133 five-hole: all five former residuals covered

**Source accepted, 2026-12-03.** This is an exact research handoff, not a global BB(6) proof.

The five-hole table `1RB0LF1RC---0RD---1LE---0LA------1LA` queries B1. After Agent30's modular refinement, ordinary children 08, 10 and 21 had a total of five exact one-hole residual tables. This work supplies unconditional weighted Covers for all five. The existing conditional branch wrappers still need their receiving proof consumed.

## New witnesses

| Branch | Exact residual table | Method | Abstract configurations |
|---|---|---|---:|
| 08 | 1RB0LF1RC0RC0RD1RB1LE1RE0LA---0RE1LA | lag-2 XOR RLE (3,2,2) | 3383 |
| 08 | 1RB0LF1RC0RC0RD1RB1LE1RE0LA---1RB1LA | lag-2 XOR RLE (3,2,2) | 2932 |
| 10 | 1RB0LF1RC0RE0RD0RB1LE0LF0LA---0LC1LA | lag-1 XOR RLE (2,1,2) | 1232 |
| 21 | 1RB0LF1RC1RD0RD0LD1LE1RB0LA0LB---1LA | exact affine return | — |
| 21 | 1RB0LF1RC1RD0RD1RC1LE1RB0LA0LB---1LA | exact affine return | — |

The FAR checker is the existing Lean TwoSidedAutomata theorem. Discovery transforms each pushed bit by XOR with the bit lag positions earlier, retains the lag-bit suffix, and RLE-compresses the resulting difference word. Alternating stretches can become constant stretches under this transformation. This is a new certificate-search descriptor, not a new trusted checker. Reproduce the committed leaf sources with `node xor_rle.cjs` from this directory. The kernel checked the aggregate theorem `BB6.Agent10Raw133XorBank.all_cover` at commit febbfddf865c7c428f7fe6f56358bd7d7deec699 in [run 47153597915](https://github.com/FlareZ123/bb6/actions/runs/47153597915).

The growth proof `Agent10Raw133Growth.lean` handles both C1 variants. In head-near order, the A0 family at index j has left tape including the scanned zero
`0 1^(10j+7) 0 1^(2j+3) 0 1^11 0 1`
and right tape `1010101010101001`. Its exact first entry is 866 or 856 primitive steps, and the j-th return has cost 80j+344 or 80j+340 respectively. The parameterized `double_sweep` lemma transfers an odd leading run by two inductively repeated left and right sweeps for arbitrary untouched tails. The final fixed excursion restores the right word and advances j. `never_of_growth` proves nonhalting for every compatible completion, hence `Cover (WeightedBound B)` for every B. The source closure, including `BB6.Agent10Raw133Growth.cover`, passed [run 47155367776](https://github.com/FlareZ123/bb6/actions/runs/47155367776) at commit 668c0a6f5ffb6f9f1464c6440fa6d11a14933a30.

## Receiving consumers

In the neighbor directory, batch2 is branch08, batch3 is branch10, batch4 is branch21. Each applies the original `child_cover_of_residuals` theorem to the new exact target tables, via definitional equality of literals, and exports `child_cover`. They are prepared by the existing shared source-closure workflow. Their source acceptance and the full five-hole parent join are tracked separately.

The growth module was renamed to avoid an existing Agent38 module basename collision; theorem bodies unchanged.
