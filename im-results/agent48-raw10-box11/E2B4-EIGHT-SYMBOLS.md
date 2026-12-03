# Eight-symbol invariant for four B4 cylinders

The four one-hole tables are
`[8,2,11,4,17,13,11,21,2,25,f0,f1]`, where `f0 ∈ {8,16}` and `f1 ∈ {4,24}`. The missing E1 entry is never inspected. All four variants have the same macros (same exact step counts). The original-source Lean proof is in [E2B4EightSymbols.lean](E2B4EightSymbols.lean); do not claim a covered cylinder before the source and receiving gates pass.

## Configuration language

Use the SweepPumping zipper, with head included in L, and the rest of the right tape R. At the canonical checkpoints, state A, R empty, L = 01111 followed by a list of symbols (z,a) encoding a run of z zeros and a ones, followed by a final zero. The initial list is empty; it is reached in 10 steps.

Allowed symbols: 12, 16, 24, 26, 42, 46, 54, 56. The first symbol (if any) is 12 or 16, the last is 16,26,46 or 56. The allowed ordered adjacent pairs are:
```
12→12,16,54,56
16→24,26
24→24,26,42,46
26→12,16
42→12,16,54,56
54→24,26,42,46
```
A symbol's z is called small if 1 or 2. A big symbol has z=4 or 5. The graph admits some extra words not observed on the blank trajectory. All of them are safe and the language is closed.

## Exact two-pass rewrite

Start from A(01111 L, empty). In 19 steps, F(L,001111).
For each small symbol (z,a), F consumes 0^z 1^a from the left and inserts, after the fixed right prefix 00, a fragment
- z=1: 1^a 0, cost 4+5(a−1);
- z=2: 1^(a−1)010, cost 6+5(a−2).

When the first big symbol (z,a) is reached, six steps produce A(0 enc(z−3,a) L,1010R), where R is the remaining right word after its original prefix 00. At the end marker instead the same six steps produce A(00,1010R). Four more steps consume 1010 and prepend four ones behind the current zero. The right sweep consumes each saved fragment, returning the head to zero and prepending (behind that zero) its left-word contribution:
- z=1: 0^(a−1)11;
- z=2: 11 0^(a−2)11.
The cost equals the fragment length. These identities hold with arbitrary untouched tails. Finally the right word 1111 is consumed and the local reset produces A(01111011 L, empty) in 15 steps.

The resulting abstract word transformation uses a pending zero count b, initially 1. For a small symbol (z,a), emit (b,2z), set b←a−z, then continue. At the first big symbol (z,a), emit (b,6), then (z−3,a), then copy the entire untouched suffix. At end emit (b,6).

This rewrite exactly describes the tape output, including the final explicit zero. Its closure follows from a finite local argument: check first-symbol output, adjacent output pairs from original triples, terminal output pairs, the stop-boundary pair, and the adjacency of the shrunk stop symbol to the original untouched suffix. The 20-edge graph above is closed under those checks. In particular no illegal zero count 3 is generated. The graph proof plus exact two-pass transition proof gives positive-length returns for every admissible list, not just for a finite set of observed configurations.

This is a nonperiodic inductive certificate for 100 literal tables (4 disjoint cylinders), using eight abstract symbols rather than a fixed parametric word. No global decrement is claimed.
