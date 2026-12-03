# Raw30 / ZeroRE / 1RD rows 31 and 33: common seven-phase growth proof

**Mathematical result:** both exact F1-hole partial tables never query F1 from blank, hence every compatible completion is nonhalting. The proof uses arbitrary-tail finite kernels, two independent inductive sweeps and seven fixed central rewrites. The paper derivation and 374 direct JS checks are complete. **Both original-source nonhalting theorems are kernel-accepted in [47062866234](https://github.com/FlareZ123/bb6/actions/runs/47062866234), source 187b5e5ea264de60fe87099bff51b12fe2c77531, with standard axiom audit.** Do not count the complete parent Cover or a global roster decrement until the remaining witnesses are joined.

- 31: `1RB1LB1RC0LD0RD0RE1LB0LA1RD0RF0LB---`
- 33: `1RB1LB1RC0LD0RD0RE1LB0LA1RD1RF0RD---`

## Notation and exact return law

Use the original SweepPumping zipper: `A(l,r)` has the scanned cell first in l; l then lists cells to the left, while r starts immediately to the right of the head. All lists are nearest-first, with implicit zero padding. We preserve exact lists, including trailing zeros. For a finite vector u of positive run lengths, let Z(u) concatenate 0 followed by u_j ones for each entry. Define P=01111, Q=00101, W=Z(9,2), T0=Z(14,14,2,4,2,6).

| i | V_i = Z(vector) | d_i | central cost row 31 | central cost row 33 |
|---|---|---:|---:|---:|
| 0 | (2,2,2,2,6,7,2,2,2,2,2) | 0 | 24 | 22 |
| 1 | (9,2,2,6,7,2,2,2,2,2) | 1 | 157 | 141 |
| 2 | (2,2,3,7,4,2,9,2,2,2) | 0 | 24 | 22 |
| 3 | (9,3,7,4,2,9,2,2,2) | 0 | 178 | 164 |
| 4 | (8,12,4,16,2,2,2) | 1 | 33 | 29 |
| 5 | (2,17,4,16,2,2,2) | 0 | 24 | 22 |
| 6 | (24,4,16,2,2,2) | 1 | 235 | 207 |
| 7 | V0 followed by W | — | — | — |

Set C_i(n,T)=A(01 P^n V_i T,0). For arbitrary n>=0 and arbitrary finite left tail T, one full seven-phase return is

```
C_0(n,T) -> C_0(n+3, W T)
row 31 cost 112 n + 904
row 33 cost  98 n + 816
```

The exact blank-start prefixes reach C_0(14,T0) in **7140** primitive steps for row 31 and **6390** for row 33. Consequently the authentic family C_0(14+3k,W^k T0), k>=0, has a fully defined positive-cost return for every k. This yields arbitrarily long prefixes without a missing transition. Determinism and compatibility then imply all-time original-machine nonhalting for every completion.

## Finite premises and induction

The following three kernels hold on arbitrary untouched tails L,R. The notation uses exact zipper lists rather than a normalized physical tape.

```
A(01 L,0)           -> A(11 L,Q)             12
A(11 P L,Q R)       -> A(11 L,Q Q R)          5
A(01 L,0 Q R)       -> A(01 P L,0 R)          11 (31), 9 (33)
```

For each i, the central finite kernel is

```
A(11 V_i L,Q R) -> A(01 V_(i+1) L,0 Q^d_i R)
```

with the exact cost c_i in the table. These kernels require no inspection of L or R. The independent JS checker uses distinct opaque tail markers and refuses to read them; it also checks the exact seed and representative finite phases. In Lean the corresponding universal kernels are literal reductions, not numerical induction guesses.

From C_i(n,T), initialization and n applications of the left kernel reach A(11 V_i T,Q Q^n) in 12+5n steps. The central kernel reaches A(01 V_(i+1) T,0 Q^(d_i+n)) in c_i steps. Apply the right kernel n+d_i times to restore the left packets. Thus the exact phase is C_i(n,T) -> C_(i+1)(n+d_i,T) with cost 12+5n+c_i+r(n+d_i), where r=11 or 9. Combining the seven phases with d=[0,1,0,0,1,0,1] gives the stated total and inserts W into T. No condition on the rest of the tape or a predicted future right-gap itinerary is needed.

## Reproduction and handoff

- `node im-results/agent32-raw30/ZeroREOneRD3133Growth.js` checks the opaque-tail kernels, 336 phase cases, 2 blank seeds and 16 complete cycles (374 checks total).
- [Original-source Lean proof](Raw30ZeroREOneRD3133Growth.lean), using the already accepted shared table from [Raw30ZeroREOneRD3133Sweep.lean](Raw30ZeroREOneRD3133Sweep.lean) and SweepPumping soundness. Exports `BB6.Agent32Raw30ZeroREOneRD3133Growth.Row31.never` and `...Row33.never`, each with the exact receiving table in its namespace. The blank entries use 300-transition chunks to avoid a giant reduction.
- Reuse the existing manual `agent32-raw30-parallel.yml` workflow, choice `ZeroREOneRD3133Growth`, on a pinned source revision. Standard-axiom audit is required for both never theorems.
- All nine originally hard unresolved 1RD leaves have manual source proofs. The other 45 block and 39 late-query candidates still need checked replay and the complete 1RD join. No unconditional parent Cover is claimed here.

The prior prefix-only and independent product-grammar searches failed because the transient central words require correlated left/right evolution. The return at the right blank boundary avoids that obstacle: both growing packets are exactly transferred by fixed kernels, while the central word undergoes a finite seven-phase cycle.
