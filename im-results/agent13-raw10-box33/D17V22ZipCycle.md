# D17V22 record 13: translated zipper cycle

**Status:** a concrete cycle witness is present in Lean source; its isolated source audit and the complete D17V22 cylinder replay are still running. The independent simulation below is corroboration, not a replacement for those kernel checks.

The exact six-state, two-symbol table is:

`[8, 14, 11, 18, 1, 13, 17, 6, 22, 11, 4, 0]`

The last entry is the only halting transition. From the blank start, the machine reaches state B (state index 1), head position 56, at step 9,078. A 444-step block returns to state B and moves the head to position 66.

Let (T_0) be the tape at step 9,078, (T_1) the tape after the next 444 steps, and (W=0101010010). The independently simulated block satisfies:

- the head remains at or to the right of boundary 51 throughout the block (observed range 51–76);
- all tape cells left of 51 are unchanged;
- the ten cells 51–60 become exactly (W);
- for every old position (x\ge 51), the new tape at (x+10) equals the old tape at (x);
- the control state returns to B and the head advances by 10.

Thus the block inserts (W) at boundary 51 and shifts the entire old suffix ten cells right. The same transformation repeats: after (k) blocks the head is at (56+10k), the state is B, and the tape begins with (W^k) at boundary 51. The first three blocks were independently simulated, yielding (W^3), head 86, and step 10,410.

The Lean certificate is [`Box33D17V22Cycle.lean`](Box33D17V22Cycle.lean). Its finite check is `zipCycle partialTable 9078 444 true 51 = true`; `compatible_never` applies the generic `zipCycle_sound` theorem. The standalone audit workflow is `.github/workflows/agent13-d17v22-cycle-audit-v2.yml` (run 46232627715 at dispatch), and the full cylinder replay is run 46232804035. The reproducible independent simulator is [`verify_d17v22_zip_cycle.py`](verify_d17v22_zip_cycle.py).

The previous parent replay 46024678907 used an older generator and left all 35 hard-bank records unresolved. The current `replay_direct.py` maps all 35 records to their corresponding source proof modules, including this cycle. Do not claim the D17V22 parent Cover until the current source audit and full-cylinder sourceBound both succeed.
