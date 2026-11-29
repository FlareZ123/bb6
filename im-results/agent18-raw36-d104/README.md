# Raw36 D1=0LE (D104): corrected canonical census and residual certificates

## Proven results and limits
The earlier zero-open / 86-step candidate report was incorrect. The exact
machine `1RB0LF_1RC0RB_0RD1LE_0LD0LE_1LA1LF_1LC---` makes 1136 ordinary
moves before its halt, with weighted score 1137 for zero blank delay.
`Raw36D104Witness1136.lean` proves that a Cover at 1136 is impossible;
`Raw36D104Witness.lean` independently supplies a 743-score counterexample.
The weighted target for the new tree is 2100. This is **not yet a proved
upper bound**. `Raw36D104Cut.lean` establishes the parent Cover conditional
on 15 children; nine direct children are proved by translated cycles.

## Corrected candidate census
Parent: `1RB---_1RC---_0RD---_0LD0LE_------_------`; cut 5; first unknown
query E1 at ordinary step 6. All 24 E1 branches were run with the corrected
search, short=80, period=60, long=2000, longPeriod=256, maxNodes=1200000.
3,730,560 child tree nodes, 155,439 splits, 2,711,256 cycle leaves, 61,866
internal FAR leaves, 741,895 last leaves, 897,334 possible first-hole halts
at splits, 60,104 distinct OPEN tables. Max observed candidate weighted
score 1142. Sorted OPEN roster SHA256:
`584ea84f4f6594949996c04c132eead34de829d56a8e7ddba234385d10502630`.

Exact disjoint partition of the 60,104 OPEN roster:
- 58,657 FAR candidates via 441 D110 seed DFAs;
- 1,368 structured candidates via 27 D110 parameter families;
- 75 newly discovered/replayed structured certificates, all locally
  independently kernel-checked under Lean 4.36.0-rc2; standard axioms only;
- 3 late translated cycles, locally kernel-checked in Raw36D104Late.lean;
- ONE unresolved literal: `1RB1LD_1RC0RB_0RD1RF_0LD0LE_1RA1LE_---0LD`.

The 75 new structured rows reside in new-structured42.tsv (42), 
new-structured25.tsv (25), compressed-hard16.tsv (2), compressed-hard6.tsv
(6). The latter eight use explicit replayable finite DFA pairs, not oracle
claims. The 25 were checked after incidence quotient compression; the 42
were checked directly. The 58,657/1,368 inherited candidates and the
full canonical audit tree still need source compilation. No D104 root
acceptance or global frontier decrement is claimed.

## Reproduction
1. Run `node discover.cjs 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23`.
2. Download `found.tsv` from D110 artifact 15266667082 (SHA256
   ed56aa2f9f27a140ad580d3b6f88a8bcfc70a5479eb32fdb29489663b0bdad67)
   and `structured.json` from D110 artifact 15266524122 (SHA256
   a56b0a2558ee5576ce2de4f40069a39349d06e10764ea4aec70a29ed2c9c5560).
3. Run `python prepare_banks.py . /path/to/found.tsv /path/to/structured.json out`.
   This script packages the previously locally reproduced partition; the
   complete end-to-end script itself has not been rerun since packaging.
4. `python compress.py new-structured25.tsv compact25.tsv`; then use
   `python emit.py compact25.tsv /path/to/generated/D104Extra` and similarly
   for the other banks (unique output prefixes give unique namespaces).
   Compile each generated module against the exact existing
   TwoSidedAutomata/FARCheck closure and audit its axioms. The newly
   namespaced emitter is a packaging improvement over the locally tested
   identical proof bodies. Original source-checks used existing D112
   dependency objects. FAR candidates must go through the FAR checker,
   not the Python discovery implementation.

## Remaining research
The holdout has F0 undefined and no observed halt in a million ordinary
steps. At A0 after E0, B clears the immediately rightward 1-run, B0
writes 1, C either reads 0 or 1, and F0 is reached precisely if that
C1 is followed by 0. Thus a proof can target the absence of a singleton
1-run at that position, not a general numerical score bound. Sampled
retreat/sweep starts show right suffix runs all at least two except the
initial one-bit case; recurrent right tails include `(0 11111)^k`. This
observation is not yet an invariant. Symmetric run length / xor-run
summaries, periodic suffix pumping, and run-phase refinements have
failed on this exact last literal. Try macro induction on the run
language or an automaton preserving correlation between left/right
sweeps. Once the leaf is solved, assemble all 15 nontrivial E1 branches
using the existing D112 semantic join architecture, with finer sharding
for the large child trees, and consume Raw36D104Cut.cut2100.
