# Raw13 C/E state quotient: four gap cylinders reduce to Skelet #26

## Exact original-semantics result

The four literal one-hole tables

```
1RB1LD_1RC0RB_1LA1RE_1LF0LA_1LA1RC_1LC---
1RB1LD_1RC0RB_1LA1RE_1LF0LA_1LA1RC_1LE---
1RB1LD_1RC0RB_1LA1RE_1LF0LA_1LA1RE_1LC---
1RB1LD_1RC0RB_1LA1RE_1LF0LA_1LA1RE_1LE---
```

have identical halting times for every common F/1 completion. Merge E into C, leaving head position and tape unchanged. The two merged states have identical write/direction behavior on both symbols, and their successor states agree after merging. All 25 fillings of F/1, including halt, are covered by the quotient map. The zero-delay functions of the four completions agree, so the transfer holds at every weighted threshold.

The source module [Raw13Coupled6Quotient.lean](Raw13Coupled6Quotient.lean) proves `literal`, `run_quotient`, `same_halting`, `same_weight`, and `cover_transfer` with no semantic-model duplication. Lean 4.36.0-rc2 compiled the file against the accepted original-source dependency objects in artifact 15248054208 (run 46103800697). Axiom audit: `same_halting` [propext, Quot.sound]; `cover_transfer` and `cover_of_sk26` [propext, Classical.choice, Quot.sound].

## Known five-state target, and remaining formal dependency

The common halt-filled quotient has only A,B,C,D,F reachable. Rename F to E. The table is exactly Skelet #26:

```
1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LC---
```

The nonhalting theorem for this exact five-state machine already exists in Coq-BB5, [Skelet26.v](https://github.com/ccz181078/Coq-BB5/blob/main/BusyCoq/Skelet26.v) (source blob 4e5b4f4029efa30024568b0ad9597d6f2206b129, theorem `nonhalt`). The [published proof synopsis](https://wiki.bbchallenge.org/wiki/Skelet_26) identifies the shift-overflow counters and reset invariant. Thus the four six-state cylinders, comprising 100 concrete completions, are mathematically nonhalting via the published theorem and the checked quotient transport. The Lean bridge `never_of_sk26` proves all completions nonhalting assuming `NeverHalts sk26`; `cover_of_sk26` gives the corresponding Covers at any N. No Coq theorem is silently installed as a Lean axiom. For unconditional original-source Lean closure, port the existing Skelet26 counter proof to the repository semantics; then attach the four literal covers. Do not independently rediscover the known shift-overflow counter or count an accepted source-CI closure yet.

Even without that port, the four weighted cover obligations are equivalent to a single representative obligation by the unconditional Lean theorem `cover_transfer`. The fifth related table with E0=0LE is outside this exact step-preserving family and requires a separate stuttering simulation.

## Unconditional closure (2026-11-28)
The Skelet 26 nonhalting proof is now ported, including its arithmetic reset invariant and an original-machine simulation bridge. The five files Raw13Sk26Tape, Raw13Sk26Digits, Raw13Sk26Counter, Raw13Sk26Reset, Raw13Sk26Invariant (all .lean) were compiled locally using Lean 4.36.0-rc2 with the accepted original-semantics dependency objects. The final theorem BB6.Agent46Raw13Sk26.never covers every compatible completion of each of the four literal cylinders. Axiom audit: propext, Classical.choice, Quot.sound only. Thus 100 distinct completions are proved nonhalting; there is no conditional external theorem premise. The existing Coq proof of Skelet 26 (ccz181078/Coq-BB5, BusyCoq/Skelet26.v) supplied the counter/reset argument; this is a new Lean transport to the Raw13 cylinders, not a claim to have discovered that old five-state result. The generator attaches these four certificates. Full sibling consumer acceptance is a separate obligation.

## Fifth cylinder by stuttering simulation
Raw13Sk26Stutter.lean proves nonhalting for 1RB1LD1RC0RB1LA1RE1LF0LA0LE1RC1LC--- (25 further completions). The simulation boundary invariant says E has a 1 immediately to its left. Its E0 transition writes the existing 0 and moves left, E1 restores the original position in C without changing the adjacent 1, and C0 performs the intended quotient transition. This gives three primitive steps rather than one, while every other reachable row simulates one step. Progress is at least one step per reference step. The kernel-checked original-semantics theorem never and cover bound have only propext, Classical.choice, Quot.sound. The literal certificate is attached to the 1RC sibling generator. Total in this cluster: five cylinders, 125 completions.
