# Raw10 rectangle-33 child D18V16

Exact source child: `Box33D0.child 18 16`, 25^6 = 244,140,625 compatible tables. Proposed weighted bound 1,000,000. The direct first-hole discovery closes all leaves, but the complete enclosing `sourceBound` theorem has not yet been accepted. Source run [46264389988](https://github.com/FlareZ123/bb6/actions/runs/46264389988), queued at 12:50:55Z, revision `68fc7adf4c3eb1e0f937c9eb570c425afa331245`.

## Local kernel-certified hard leaves

All six exact hard residuals are now proved nonhalting with the existing original-source checkers:

| M | Full transition codes (0=halt) | Proof | Axioms |
|---|---|---|---|
| 0 | 8,18,11,7,1,13,18,4,16,22,0,10 | 18n+17 pump | propext, Quot.sound |
| 1 | 8,20,11,7,1,13,18,4,16,24,0,10 | 16n+17 pump | propext, Quot.sound |
| 2 | 8,22,11,7,1,13,18,4,16,10,0,18 | 18n+17 pump | propext, Quot.sound |
| 3 | 8,24,11,7,1,13,18,4,16,10,0,20 | 16n+17 pump | propext, Quot.sound |
| 4 | 8,7,11,9,1,13,18,22,16,0,4,14 | width-8 block-run two-sided automaton | propext, Classical.choice, Quot.sound |
| 5 | 8,11,11,0,1,13,18,22,16,3,23,19 | 44n+23 pump | propext, Quot.sound |

For the pumping leaves, the blank entry is step 1, and the invariant zipper configuration has state B, left list `01` (current cell first), right list `(11111)^n`; each affine positive-cost recurrence increases n by one. Agent48's existing AutoPump discovery supplies actions; original `Agent46AutoPump.check_never` proves all compatible completions never halt. The width-8 block-run abstraction has 526 and 358 discovered stack states, with 4806 relation configurations, compressed to 213 and 249 stack states and 2038 relation configurations. The exact finite certificate is independently kernel-checked by original `TwoSidedAutomata.never`.

Local Lean 4.36.0-rc2 verification completed at 12:59Z. For the pumping proofs, all six transitive source modules were freshly rebuilt from accepted artifact 15236094425, with Git blob hashes matching the current repository. Exact source blob for `Box33D18V16Pump.lean`: ab6bbe274a1dbb9075be3c4552751927be7fce3a. For the automaton, all 75 relevant source/olean pairs in accepted D17V21 artifact 15241573952 were SHA256-verified against its manifest, with current source blobs matching `Box17AuditCore`, `TwoSidedAutomata`, `Box33DirectTree`, and `Box33D0Cut`. Exact source blob for `Box33D18V16Block8.lean`: 5f0648d176e7474b98da60c2af4164985ef6ca45. No `sorryAx` or native_decide. The source dispatch checks equality of each exact partial table to its tree leaf.

## Discovery counts

Short tree: 10465 open leaves; n-gram closes 9876, leaving 589. Extended deterministic first-hole tracing yields 518 final RLE leaves (completion mass 37358), 70 halt leaves (mass 94, maximum 485 ordinary moves), 24 one-sided cycles and 1 full cycle. RLE closes 512, leaving precisely the six tables above. This census is untrusted witness discovery. Only the full tree proof can close the child.

The new six locally checked leaf lemmas are rigorous mathematical results; the child remains an enclosing proof obligation until the direct generated tree compiles. Do not decrement the canonical roster on the basis of these local leaves.
