# Raw10 rectangle-33 child D18V2: source-accepted Cover

Exact child: `Box33D0.child 18 2`, with six unassigned rows and (25^6=244,140,625) compatible completions.

**Accepted theorem:** `BB6.Agent13.Box33D18V2.sourceBound` proves `WeightedBound 1000000` for every completion of this exact child.

- Original-source workflow: [46266709184](https://github.com/FlareZ123/bb6/actions/runs/46266709184), successful.
- Pinned source revision: `252b5e9c7b783ededf6461b717125602ca649084`.
- Full source-accepted artifact: `raw10-box33-cylinder`, artifact **15314696592**, 215,009,146 bytes, SHA-256 `7abd79bde601253bac853e359eaf86c4714fcf7fa648dcdcaa14d86015a26118`.
- The complete generated first-hole tree, exact source-child identity, Lean kernel check, and standard-axiom audit passed. The artifact is a proof input; the parent compiler rechecks its source in the parent dependency closure.

## Three hard residuals

The deterministic discovery left three exact singleton residuals after 458 final RLE leaves (455 closed by the existing RLE bank). Their proof mechanisms are complementary:

1. **M0 — finite-prefix collapse.** `Box33D18V2Prefix.lean` defines the exact six-state source table, proves a source projection into the C9Pair stream model, and proves `collapse6` by exact finite-word recurrences. `never_blank` excludes every finite halting prefix, and `compatible_never` transports that result back to every compatible machine.
2. **M1 — two-sided finite automaton.** `Box33D18V2Block5.lean` gives exact codes `[8,23,11,20,1,13,18,13,2,4,3,0]`. Its explicit left/right push-pop graphs, seed conditions, and every state-step obligation are checked by Lean reduction; `TwoSidedAutomata.never` yields `compatible_never`.
3. **M2 — affine pumping.** `Box33D18V2Pump.lean` gives exact codes `[8,24,11,6,1,13,18,19,2,9,4,0]`. The AutoPump certificate is checked by `decide +kernel`, then `check_never` proves `compatible_never`.

These local leaf proofs explain the difficult end of the discovery tree; they do not by themselves certify the other 25^6 completions. The accepted `sourceBound` is the complete cylinder theorem.

## Parent and global scope

D18V2 is one complete child Cover in Raw10 rectangle-33. It is now staged alongside D17V23, D18V16 and D18V18. The enclosing Raw10 rectangle-33 parent remains conditional on its other child obligations; no Canonical37 representative has yet been removed, and no BB(6) upper bound or exact value follows from this child alone.
