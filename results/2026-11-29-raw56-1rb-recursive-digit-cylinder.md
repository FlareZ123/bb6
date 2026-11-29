# Three Raw56 nonhalting cylinders via a recursive digit-word invariant

**Theorem.** Every compatible completion of each of the following partial machines is nonhalting from the blank tape (the unspecified F0 instruction is arbitrary):

| Frozen LE inventory index | Partial table |
|---|---|
| 22237 | `1RB1RF_1RC0LC_0RD1RA_1LD1LE_1RB0LE_---0RC` |
| 22241 | `1RB1RF_1RC0RE_0RD1RA_1LD1LE_1RB0LE_---0RC` |
| 22244 | `1RB1RF_1RC1RB_0RD1RA_1LD1LE_1RB0LE_---0RC` |

## Invariant and proof

Use the original zipper representation (left stack in nearest-first order, right stack including the scanned cell). Let g = 5 for the 0LC and 1RB variants and g = 6 for the 0RE variant. Encode a finite inductive word by

- empty = empty tape word;
- a = 0^g 1^3 (terminal);
- b(j,s) = 0^(g+2) 1^(3j+4) encode(s);
- c(j,s) = 0^g 1^(3j+7) encode(s);
- d(j,s) = 0^(g+4) 1^(3j+3) encode(s);
- e(j,s) = 0^g 1^3 0^2 1^(3j+3) encode(s).

Define advance(empty)=a, advance(a)=b(0,empty), advance(b(j,s))=c(j,s), advance(c(j,s))=d(j,advance(s)), advance(d(j,s))=e(j,s), advance(e(j,s))=b(j+1,s). The carry in c recurses strictly on the suffix, so this transformation is total.

Let cut remove four leading zeros from a nonempty encoded word and leave the empty word empty. The framed worker theorem gives a positive-length exact execution from state E with left stack 0 1^n L and right stack 0^2 1^3 cut(s), to state E with left stack L and right stack 0^(n+1) encode(advance(s)). It holds for every n, every untouched left tail L, and every finite digit word. The proof is structural induction, with an exact rightward C/A/F scan, leftward blocks, and normalization in the carry branch. All transition lemmas are checked in the repository's zipper semantics, not inferred from a trace.

At step 26 the blank computation reaches E with left stack [1] and right stack 1^7. The epoch theorem sends E([1],1^(3(j+2)+1) encode(s)) to E([1],1^(3(j+3)+1) encode(advance(s))) in a positive number of steps. Induction supplies arbitrarily long defined execution prefixes. The original zipper-to-raw soundness theorem and compatibility give NeverHalts for every completion.

## Reproduction

Source: [Raw56LE222.lean](../im-results/agent1-raw56/le/Raw56LE222.lean), commit `3cdb708b652f522aa1a89c1071e14113680d91b4`, source blob `64d18e3fb7ddef37abbebfbf03143d6757e275cb`.

Lean 4.36.0-rc2, compiled locally against the accepted source closure from run 46203664861, artifact 15286019949. The worker, epoch, generic never, and all three concrete never theorems depend only on propext and Quot.sound. No sorryAx or native_decide.

Concrete theorem names: `BB6.Agent4Raw56.LE222.M22237.never`, `BB6.Agent4Raw56.LE222.M22241.never`, `BB6.Agent4Raw56.LE222.M22244.never`.

These are three universal nonhalting results, not an assertion that the full E0=1RB parent or Raw56 is closed. The parent assembly is independently checked by the original canonical certificate checker.
