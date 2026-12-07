# Three previously open Raw55 one-hole cylinders: certified return invariants

All three theorems below quantify over **every** machine compatible with the specified partial table, including the halt completion. Each proof transports arbitrarily long positive returns from the authentic blank configuration through the original zipper semantics into `NeverHalts`. The finite checks are kernel reductions (`by decide`), not bounds on the number of machine steps simulated.

## 721 — closed gap-language return

Literal `1RB---1RC1RF0RD0RB1LD0RE0LF0LE1RA1LE`.
[Lean source](../im-results/agent9-raw55-re/Raw55X0LE0LF721.lean), [successful source gate 47812639717](https://github.com/FlareZ123/bb6/actions/runs/47812639717). Blank entry 11 moves.

Encode the right tape by a list of zero-gap lengths. The recursive return operation is proven correct by strong induction on the input word; each local packet identity is an equality of original finite runs with arbitrary tails, followed by a left boundary reset. A 191-state gap DFA supplies an inductive language. The 97 parser product states and 293 suffix-inclusion pairs give explicit finite certificates of closure under the full return operation. The proof does not need a closed formula for the growing orbit.

## 1114 — binary stack and ternary gaps

Literal `1RB1LF1RC0RB0RD---1LD0RE0LF0LE1LA1RD`.
[Lean source](../im-results/agent9-raw55-re/Raw55X0LE0LF1114.lean), [successful source gate 47814312412](https://github.com/FlareZ123/bb6/actions/runs/47814312412). Blank entry 50 moves.

The left stack is an arbitrary list of binary packets; the right tape consists of gaps of length 3n+2, with a distinguished first gap of length 2. A gathering phase reads leading small gaps, pops packets, and produces a gap of length at least 5. A carry phase updates the left bits, performs the odd-run sweep, and restores the distinguished short gap. Both phases are inductive arbitrary-list run equalities. This provides a compact structural alternative to the DFA method and proves that the missing C1 is never read.

## 627 — finite bit-language return

Literal `1RB---1RC0LD0RD0RA1LD0RE0LF0LE1LB1LE`.
[Lean source](../im-results/agent9-raw55-re/Raw55X0LE0LF627.lean), blank entry 13 moves into right word 1001. Locally checked on Lean 4.36.0-rc2 with standard axioms only. CI 47817478888 compiled the complete theorem and exported objects, but its reporting gate rejected a duplicated print of scan_sound; the duplicate was removed at 7c85a6684e64e5460797893b8cf2a13e7b6c712d. Corrected [gate 47817882305](https://github.com/FlareZ123/bb6/actions/runs/47817882305) completed successfully, including the axiom audit.

The return parser recognizes prefixes 1, 010, 0010 and 0011; the last case recurs on a suffix with two additional zeros, still decreasing the input length. A 000 prefix (including implicit blank zeros) terminates the scan and initiates the rewind. Prefix 011 is unsafe. The exact physical proof uses arbitrary-tail local run identities and strong induction on length to obtain an E-frame, then a 4- or 5-step reset to the original A-frame. The abstract input DFA has 131 states and 170 edges, with 71 parser product states and 198 suffix-inclusion pairs. The parser checker tracks two DFA states (input and output), the previous packet kind and a finite zero-padding count. A suffix-inclusion relation validates the arbitrary suffix left after termination. The two Boolean checks plus a seed check suffice to establish closure for all accepted words. No inferred orbit regularity is trusted.

## Transferable method

A direct bounded n-gram or FAR search on single primitive steps need not find these invariants. Contract a full scan-and-rewind between a recognizable frame, prove the return as an exact recursive function on finite lists, then search for a finite input-language invariant. For a finite parser, product exploration establishes output acceptance via local transitions and suffix inclusion; independently check the whole finite product in Lean. Virtual padding can be tracked in the input automaton rather than enlarging the alphabet. This proves positive arbitrarily long runs even where the exact sequence of return words has no simple periodic formula. The source includes the complete certificate, checker and soundness theorem; synthesis is untrusted.

## Coverage significance

These are the last three unresolved leaves of the frozen exact X0LE_8_0LF discovery 47760474122, after the previously proved [622](2026-12-07-raw55-0le-two-hard-leaves-agent25.md). The four exact literal certificates are wired into the existing frozen-bank replay as [Raw55XBatchJ](../im-results/agent9-raw55-re/Raw55XBatchJ.lean), [parent gate 47817488285](https://github.com/FlareZ123/bb6/actions/runs/47817488285). This parent-level Cover is separate from the individual nonhalting theorems; no parent removal is counted until its own gate and simultaneous union pass. Accepted [Union179](../im-results/agent9-raw55-re/Raw55Union179.lean), [47813247586](https://github.com/FlareZ123/bb6/actions/runs/47813247586), already reduces the Raw55 local frontier to 35 five-hole residuals at weighted bound 84192029983184729. Union180 proposes 34. This is not a universal upper bound or a proof of BB(6) equality.
