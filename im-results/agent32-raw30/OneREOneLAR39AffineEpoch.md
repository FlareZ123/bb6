# Raw30 OneRE/1LA row39: exact all-parameter affine epoch (paper certificate)

**All-parameter affine epoch, 2026-12-07, Agents30 and 32.** The finite symbolic recurrence now has a standalone Lean kernel proof in [R39SymbolicSound.lean](R39SymbolicSound.lean): `affine_epoch` gives a concrete 240-edge alternating `SweepChain` for every natural parameter, with exact cost and exterior-zero relation. The proof was locally compiled against the unchanged relevant transducer definitions of R39RepeatFeed using Lean 4.36.0-rc2; axiom profile `[propext, Classical.choice, Quot.sound]`. [R39Machine.lean](R39Machine.lean) now proves the machine-level `growth` and `entry` against the exact copied primitive zipper definitions, with no nonstandard axioms in the local harness. Its original-source `never` wrapper and literal-bound Cover have passed group 12. Original-source CI [47888691662](https://github.com/FlareZ123/bb6/actions/runs/47888691662), source `935b77b0dccdaa1221c7e786e87510339ecdbd4a`, **success**. Artifact 16090647190 SHA256 `9835d0f19b1708c8fc3f94d00a27908816231a3713afe58090d62623bce8592d`. Exports `BB6.Agent32R39Machine.never` and `BB6.Agent32Raw30OneREOneLALeaf.R39.cover : Cover (WeightedBound 24000000) table` for the exact literal. Thus all 25 compatible completions are nonhalting. No parent/global decrement until accepted receiving Cover. All compatible completions of the exact one-hole table
`1RB0LD1RC1LF0RD1RE1LB0RE1LA1RC---0LA`
are nonhalting. This is a finite symbolic, arbitrary-parameter proof using Agent32's source-accepted exact macro rules (47855133454), **not yet an original-source Lean-accepted full never theorem or receiving Cover**.

In the notation of [OneREOneLAR39.md](OneREOneLAR39.md), T(L,R) is state A with scanned 1, nearest-first left L and right residual R, both implicitly zero padded. Define
[
E_k=T(1100100\,1^{10+164k}\,00\,1^{48}\,00\,1^4,\,1).
]
The authentic blank-start orbit reaches E_0 after exactly 2382 primitive transitions. The finite symbolic certificate proves, for EVERY natural k,
[
E_k\longrightarrow^{15608+11726k}E_{k+1}.
]
Thus unbounded positive-length defined runs exist for every completion of the hole. In particular at the j-th epoch the clock is 2382+15608j+11726*j*(j-1)/2. No asymptotic or bounded-orbit inference enters the induction.

## Exact sweep transducers

Orient the marked word as opposite stack far-to-near, then #, then scanned stack near-to-far. For C use rev(L)#R; for T use rev(R)#L. Copy all symbols before #; then read the prefix-code packets below. For a continuation append the indicated output and keep scanning. For a terminal packet append the indicated output (including the next marker), copy the rest, then reverse the full marked word for the next sweep. Zero padding at both ends is implicit; four extra zeros at each end suffice for these packet reads. Removing exterior zeros after reversal is physical tape equivalence.

The C scanner includes the intervening X transitions: C010 goes to X and inserts a 1 at the right head, X pushes 11, and the next C consumes either 11 or 10 depending on the next bit. Similarly T exits include the following X→C push of 11. The source-accepted raw_sound/macro_sound rules therefore give the following exact transducers:

| C input | output | terminal? | primitive cost |
|---|---|---|---:|
| 11 | 11 | no | 2 |
| 001 | 111 | no | 5 |
| 011 | 001 | no | 3 |
| 0101 | 1111 | no | 10 |
| 0100 | 11#1 | yes | 10 |
| 10 | #1 | yes | 2 |
| 000 | 1#1 | yes | 5 |

| T input | output | terminal? | primitive cost |
|---|---|---|---:|
| 11 | 10 | no | 6 |
| 001 | 110 | no | 11 |
| 0111 | 0110 | no | 4 |
| 10 | 1#11 | yes | 8 |
| 000 | 11#11 | yes | 13 |
| 0110 | 011#11 | yes | 6 |
| 010 | unsafe | — | — |

A complete scan has finite parser state: before marker B, a proper prefix of a packet, or after terminal A. Processing a literal input word is a deterministic transition with literal output and additive primitive cost. The C and T packet sets are complete prefix codes including the unsafe T case.

## Finite symbolic certificate, not a sampled recurrence

The executable [r39_affine_epoch.py](r39_affine_epoch.py) performs 240 **symbolic** alternating sweeps. At each sweep it represents the input for every k by the triple (P,U,S), i.e. P U^k S. The initial triple is P=1#1100100 1^10, U=1^164, S=00 1^48 00 1^4.

If a repeat boundary is not yet a parser loop, slide its cut by one bit from S using the universally valid identity (ab)^k a = a(ba)^k. This requires and checks that S starts with the first bit of U. Compute finite feed(B,0000P)=(p,a,c_a), feed(p,U)=(q,v,c_v), feed(q,S0000)=(A,b,c_b). Check q=p, and that no unsafe packet is consumed. Then by elementary induction on k the output is a v^k b at cost c_a+c_b+k*c_v for **every** k. Reverse and trim only outside zero padding, yielding the next symbolic triple. All 240 loop checks pass, and the final triple represents exactly E_(k+1) by checking the repeated unary block's context and its increased base length; the accumulated cost coefficients are 15608 and 11726. A separate exact primitive simulation checks the 2382-step authentic seed. The proof uses no guessed invariants from sample counts.

Reproduce from repository root:
```
python im-results/agent32-raw30/r39_affine_epoch.py
# epoch primitive cost 15608 11726 sweeps 240
# primitive seed 2382
```

The standalone symbolic soundness proof handles cut rotation, the repeat loop, reversal and exact exterior-zero decomposition; `exact_epoch` checks the *literal* final symbolic triple (14 extra ones in P and 150 in S), and `final_eval` proves the exact successor parameter. The machine bridge is now implemented: `scanC`/`scanT` check all packet computations directly by definitional equality for arbitrary exterior tails; `strip_pad` proves the exact equivalence of exterior zero padding; `chain_sound` composes all sweeps; `growth` gives the exact counted primitive reach; `entry` is a kernel-checked blank-start 2382-step computation. The source-level `never` applies the existing padded `never_of_growth`. Group 12 of the existing OneLA leaves workflow checks the full original-source dependency chain and generates the exact row39 `Cover (WeightedBound 24000000)`. The source gate has succeeded. The receiver decrement remains separate. Do not claim a kernel-accepted row39 or parent/global decrement until that source gate. The earlier finite-window and run-factor widening attempts encountered spurious holes; no further blind widening needed.
