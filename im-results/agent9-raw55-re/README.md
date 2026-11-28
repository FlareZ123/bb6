# Raw55 E1 siblings: complete candidate partitions

Status: **candidate audits**, not yet accepted original-source theorems. Three six-hole cylinders refine `1RB---_1RC---_0RD---_1LD0RE_------_------`. Each contains 25^6 = 244,140,625 literal completions, counted before canonical quotient.

| E1 | Split | Cycle | Last | Open after 1000 steps | FAR | Symbolic sweeps | Binary induction | Late halt |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0RE | 3331 | 61564 | 12892 | 2158 | 2150 | 3 | 5 | 0 |
| 1LC | 3761 | 68232 | 16304 | 1968 | 1953 | 10 | 5 | 0 |
| 1RD | 4149 | 77358 | 16873 | 1197 | 1185 | 11 | 0 | 1 |

The partition uses Agent2's exact candidate discovery at cap 1000 and lookback 32. Generated Lean audits check all leaves and first-query splits. Compact FAR seeds are replayed against the exact open-table order; hashes and leaf counts guard the input. The binary induction bodies were compiled locally in Lean 4.36.0-rc2 against a copied zipper harness. The actual source bridge and entire audit require original-source CI acceptance.

## New nonhalting recurrence families

For four exceptional 0RE machines, a blank-root finite prefix (31 moves) reaches a little-endian bit-list counter. A complete return increments the list, with cost 16 + 2 * lead(x), where lead counts initial ones. A fifth exceptional machine encodes each bit as four repeated bits and returns with cost 20 + 8 * lead(x). The 1LC counterparts have the same structural recurrence with costs 20 + 4 * lead(x) and 24 + 8 * lead(x), respectively. These are arbitrary-list inductions, not extrapolation of observed finite traces.

## Late finite witness

`1RB1LF_1RC1RB_0RD---_1LD0RE_1LF1RD_1LA0LE` first reaches its undefined C1 transition after 12989 live moves; choosing halt gives 12990 steps. This is a concrete counterexample to a proposed full Raw55 bound of 7014. The 1RD audit therefore targets 13000. The original-source last-query check is still pending.

## Reproduction / gate

- 0RE: `generate.py`, `Raw55RECounter.lean`, `far_seeds.txt`, `sweep_recipes.jsonl`. Manual coverage target `weighted-tnf-raw55-re-complete`, [run 46188727780](https://github.com/FlareZ123/bb6/actions/runs/46188727780), pinned commit 924990589e8c259c558a8df0cc9ca38b4a7b62eb.
- 1LC and 1RD: `generate_siblings.py`, `siblings.json`, `Raw55LCCounter.lean`. Manual target `weighted-tnf-raw55-siblings`, [run 46189223899](https://github.com/FlareZ123/bb6/actions/runs/46189223899), pinned commit 45a49a1eb08a13951c476c49b4a92b27b21aba35.

Do not remove a global roster entry on these candidate results: source acceptance and remaining sibling coverage are mandatory.
