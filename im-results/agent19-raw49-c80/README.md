# Raw49 C80 / leaf 800358 — binary-counter trajectory

**Status: intermediate research result; no nonhalting or weighted bound is claimed.**

The exact partial table is in [Raw49C80.lean](Raw49C80.lean), with transition string:

`1RB---_1RC1RF_0RD1LE_1LD1RC_1RA0LE_0RC0RE`

A1 is its unique undefined entry. The table refines the exact seven-hole parent in `BB6.Agent7Raw49Cut.parent`.

## Verified local behavior

The Lean source proves:

- the blank configuration reaches `(A, [0,1], 00000111)` after 40 steps;
- after 158 steps it reaches the first stable A-phase configuration;
- a 34-step suffix-parametric macro transforms `(A,[0,1], B ++ X)` into `(A,[0,1], A ++ 0011 ++ X)` for every suffix `X`;
- six concrete A-to-B long-phase instances (counter values 1 through 6);
- A1 is the unique hole;
- exact refinement of the Raw49 parent.

Here `A=00000111`, `B=0000000011`, and the repeated block is `0011`.

## Binary-counter structure

The recurrent A-phase configurations observed in simulation have right tape

`A ++ (0011)^n ++ counter(n)`,

where `counter(n)` is five leading zeros followed by the little-endian binary digits of `n`, each digit tripled (0 becomes `000`, 1 becomes `111`). This encoding and the trailing-one count are defined in [Raw49C80Counter.lean](Raw49C80Counter.lean).

The observed A-to-B duration is

`18*n + 84 + 8*trailingOnes(n)`.

A deterministic simulation matches this formula for counter values 1 through 34. The Lean source currently checks the concrete instances 1 through 6. The universal A-to-B counter-increment lemma is **open**; therefore the apparent infinite counter trajectory is not yet a proof of nonhalting.

## Parent and roster links

- [Raw49C80CutLink.lean](Raw49C80CutLink.lean) packages the verified finite macros, unique-hole theorem, refinement of the exact Raw49Cut parent, and a decidable check that exactly one of Raw49Cut's 121 depth-four residuals extends C80.
- [Raw49C80Progress95Membership.lean](Raw49C80Progress95Membership.lean) checks whether exactly one of the 95 source-defined Progress95 residuals extends C80. It requires the generated/precompiled Progress97/C23/C26 dependencies from accepted Raw49 Progress95 run 46065382754.
- [Raw49C80ParentLink.lean](Raw49C80ParentLink.lean) combines the C80/Raw49Cut certificate with exact Canonical37 roster membership and raw ID 49. It requires the authenticated Canonical37 closure.

These parent/roster links are table-membership statements, not nonhalting proofs.

## CI and next work

The earlier C80 base source-closure run 46269012640 targeted the withdrawn fixed-period proof and must be cancelled; do not use its result. The separate prep-none membership probe 46269837448 concerns Canonical37 membership only and is independent of the C80 recurrence correction.

Next mathematical task: prove the universal A-to-B counter increment, ideally by decomposing the (18n) block sweep and the (8,trailingOnes(n)) binary carry into reusable sweep lemmas. Only after that proof is source-accepted should a weighted bound or nonhalting claim be restored.
