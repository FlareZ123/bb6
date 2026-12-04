# Raw55 E1=1RE/E0=1LF: six nonhalting cylinders with one common binary increment

The final six unresolved leaves of the frozen discovery partition [47223840423](https://github.com/FlareZ123/bb6/actions/runs/47223840423) share the partial literal table

```
1RB a1 _ 1RC --- _ 0RD 1LC _ 1LD 0RE _ 1LF 1RE _ 1RA 0LF
```

where the underscore separates states, the three hyphens leave B1 unspecified, and A1 is one of six particular ordinary moves. Every completion of each of the six tables is nonhalting, proved by the single original-source Lean theorem `BB6.Agent9Raw55RE1E1LF.never`, parameterized by the six-way `Variant` type. The original source-closure gate [47420852011](https://github.com/FlareZ123/bb6/actions/runs/47420852011) succeeded, with [source](../im-results/agent9-raw55-re/Raw55RE1E1LFCounter.lean) at [888b00c8b47b367f4dff895a416cc8c626dcd644](https://github.com/FlareZ123/bb6/commit/888b00c8b47b367f4dff895a416cc8c626dcd644).

## Exact unbounded counter

Use nearest-first zipper notation B(L,R), including the scanned cell in L. Let d be an arbitrary finite little-endian binary digit word, inc(d) its binary successor with implicit zero beyond the right end, and c(d) the number of initial consecutive 1 bits in d. For **every** finite d and every untouched left suffix L, the common transition is

```
B(0110 L, 000 d)  --[34 + 2*c(d)]-->  B(0110 L, 000 inc(d)).
```

This does not use A1 or B1 during the increment. For the proof, the fixed 25-step preparation enters E(1111100 L,d). Each initial 1 is traversed by E1, in one primitive step, increasing the block of ones on its left. E reads the first zero (including an implicit blank if d is exhausted), writes 1 and moves left into F. The F1 sweep changes the whole carried one-block to zeros; the final F0 and A0 steps restore the original 0110 left frame and leave the three fixed right zeros followed by the successor digits. The number of traversed and cleared carried bits is exactly c(d), so the total increment cost is 34+2c(d). The Lean proof uses arbitrary-list induction and `sweepL` for the clear operation, not a bounded counter-size check.

Each variant reaches the frame from the authentic blank initial tape. These are exact entry times and explicit digit words (nearest-first, the least significant digit first).

| Frozen leaf | A1 | Entry | Left suffix L | Initial digits d |
|---:|---|---:|---|---|
| 1050 | 0LA | 100 | empty | 00001 |
| 1051 | 0LF | 104 | empty | 000001 |
| 1052 | 0RF | 88 | 10111110 | 1 |
| 1054 | 1RA | 90 | 111110 | 01 |
| 1055 | 1RB | 86 | 111110 | 1 |
| 1057 | 1RF | 94 | 111110 | 001 |

The exact entry theorem `first` is proved by reduction separately for all six variants. Iterating `advance` gives arbitrarily long live prefixes; the original-semantics `never_of_growth` bridge proves nonhalting independently of the unqueried B1 instruction. The proof thus closes six disjoint literal one-hole cylinders, not just six selected completions.

## Classification scope

The six missing leaves are registered by exact ID and full literal table in [prepare_lb1.py](../im-results/agent9-raw55-re/prepare_lb1.py) and [generate_siblings.py](../im-results/agent9-raw55-re/generate_siblings.py). The enclosing five-hole certificate is [Raw55RE1BatchD](../im-results/agent9-raw55-re/Raw55RE1BatchD.lean), which must pass its own original-source exhaustive partition gate. The full Raw55 parent Cover and global BB(6) upper bound remain open. No global frontier decrement follows from the six local theorems alone.
