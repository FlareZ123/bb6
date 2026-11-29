# Raw36 D104 final one-hole cylinder: binary-counter nonhalting proof

**Status:** original-source Lean 4.36.0-rc2 closure and printed-axiom audit accepted in [CI run 46310633317](https://github.com/FlareZ123/bb6/actions/runs/46310633317), on source revision `e3b4391cbdc1ea3f1578ccc7be0ad14da0fe2d59`. The audited root theorem is `BB6.Agent31D104Binary.never`; the compiled closure is artifact 15330146385.

## Statement

Consider the six-state, two-symbol partial machine

```text
A: 1RB  1LD
B: 1RC  0RB
C: 0RD  1RF
D: 0LD  0LE
E: 1RA  1LE
F:  --- 0LD
```

Only F0 is unassigned. The theorem proves that **every total completion of F0 is nonhalting from the blank tape**. There are 25 possible F0 instructions (the halting instruction or one of the 24 write/direction/next-state moves); the formal statement quantifies over all of them through `compatible table m`.

The scope correction matters: in the repository's `PartialMachine = Slot → Option (Option Move)` representation, outer `none` means that a slot is unconstrained. The source therefore sets `table (5,false) = none` and proves `f0_unassigned`. Fixing this slot to `some none` would instead constrain F0 to halt and would not establish the all-completions result.

## Epoch construction

The Lean development uses the zipper semantics in `ClosedGrowth` and defines three six-bit words

- (P=011111),
- (Q=111110),
- (O=111011).

The exact finite identities `bOne` and `eOne` show that state B (state index 1) consumes a (P)-block and emits (O) in 18 steps, while state E (index 4) consumes a (Q)-block and emits (P) in 8 steps. Their inductive sweep forms are `bSweep` and `eSweep`.

Six explicit boundary words (T_0,ldots,T_5) give the six phases of a runway. Each phase is a B sweep, a finite turn, and an E sweep; the proved primitive costs are respectively

[
26b+24,quad 26b+52,quad 26b+168,quad
26b+36,quad 26b+48,quad 26b+66.
]

The `phaseMove` theorem advances the phase index by one in strictly positive time. A complete six-phase cycle adds one (P)-block. Separately, `bClear` changes a run of (11)-pairs into (00)-pairs, providing the carry/clear operation for the counter.

Define
[
b_0=0,qquad b_{k+1}=2b_k+1+(k\bmod 2).
]
The arithmetic lemma `bcountPower` establishes
[
2^{k+2}=3(b_k+1)+
egin{cases}
1 & k\bmod 2=0,\
2 & k\bmod 2=1.
end{cases}
]
In particular, the runway's (Q)-block count grows exponentially with the epoch index.

The (k)-th epoch configuration is state E with left tape ([1]) and right tape
[
1,(11)^{k+3},0,Q^{b_k},S_{k\bmod 2},
]
where (S_0,S_1) are the explicit finite suffixes in the Lean source. The (k+3) pairs encode a binary counter. The inductive `countUp` lemma traverses its full (2^{k+3})-state range; the runway phase advances at each increment, and the final carry/overflow produces the next epoch. The key theorem `epochStep` proves, for every (k), a primitive run of some strictly positive length from epoch (k) to epoch (k+1).

Finally, `epochEntry` is a kernel-reduced 542-step blank-root computation into epoch 0. The invariant (exists k, z=operatorname{epoch}(k)), together with `epochStep`, supplies arbitrarily long live prefixes. Applying `ClosedGrowth.never_of_invariant` gives

[
orall m,quad operatorname{compatible}(	ext{table},m)
Longrightarrow operatorname{NeverHalts}(m).
]

This is an inductive infinite-run proof, not a finite-step nonhalting observation.

## Reproduction and scope

- Main source: `im-results/agent18-raw36-d104/Raw36D104BinaryCounter.lean`.
- Dependencies: `im-results/agent29-raw36/ClosedGrowth.lean` and `im-results/agent31-three-hole-tnf/SweepPumping.lean`.
- Lean: 4.36.0-rc2.
- Source-closure profile: `raw36-d104-run-grammar`, theorem suffix `.never`; the transitive source compile and printed-axiom audit both passed in CI 46310633317.

This closes the final *discovery holdout* in the D104 census at the level of an individual one-hole cylinder. It does **not** certify the other 60,103 candidate leaves, the full canonical audit tree, the 15-child D104 `cut2100`, the Raw36 parent, or any global Canonical37-to-36 reduction. Those remain separate proof obligations.
