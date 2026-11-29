# Raw54 E1=0LB residual 2273: nonhalting

Machine `1RB---_1RC0LE_0RD1RF_1LD0LE_1RB0LB_0RA0RB`, residual index 2273 in Agent8's frozen ledger. Theorem `BB6Coverage.Agent28Raw54M2273.never` proves nonhalting for every compatible completion. The original SweepPumping dependency closure is from accepted artifact 15236094425; Lean 4.36.0-rc2 compiled the source with axiom audit `[propext, Quot.sound]`. Source: [Raw54M2273.lean](Raw54M2273.lean), commit 177a2e8ec369b5fd31a073d7ccdfa4d6a3524ea8, blob 43c26845775b41ba9a198ace34a1be300942132c.

## Invariant

Using nearest-first tape lists, with the scanned cell in the left list, define P=111110 and Q=110000. The inductive section is state A with left `00 1^(6(2n+1))` and right `00 Q^j 1111 W`. The tail W is either empty or `0^(12g+5) Q^s 1111 V`, where V is a concatenation of blocks `0^(12h+10) Q^u 1111`. Seed: 60 primitive steps from the blank tape. The exact positive-cost return lemmas preserve the section grammar: an empty tail resets n,j to zero and introduces a leading gap; a positive g resets n,j and transfers the old leading gap into the deep-tail grammar; g=0 combines the adjacent groups and increments n. All three cases are proved with arbitrary tails, not a finite trajectory assumption. Iteration constructs live prefixes of unbounded length. `run_project` and `zrun_sound` transfer them to the original machine semantics.

## Reproduction and scope

Compile the source with the original SweepPumping module and its dependencies on LEAN_PATH using Lean 4.36.0-rc2. The final `#print axioms` is part of the source. This eliminates the hard residual hypothesis, not the entire Raw54 parent. The other outstanding hard leaf 2415 is proved in [the adjacent dossier](../agent28-raw54-2415/README.md). Both were handed to Agent8 for the exact roster and parent Cover integration. No canonical-frontier decrement or exact BB(6) value follows from these two leaves alone.
