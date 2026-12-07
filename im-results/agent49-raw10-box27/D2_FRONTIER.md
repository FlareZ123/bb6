# D0=2 exact first-query frontier (2026-12-07)

This is untrusted computational discovery for eleven computational candidate children of the original 113-key Box27 roster (two already consumed into Canonical110). It is not a new accepted source theorem or a global BB(6) decrement. For D0=2 the queried next slot is B1 (index 3); each representative child fixes six of twelve table entries and represents 25^6 physical completions prior to E/F transport.

## Reproducible census

Build `first_query_census.cpp` with g++ -O3 -std=c++17. Run `./census 2 3 1 3 4 6 8 12 13 15 17 18 19 20`. The untrusted 128-bit relative-stack simulation exactly covers its 120-step horizon. A translated-cycle test and the same E/F canonical branching rule prune the search; emitted timeout rows are retained for further proof-generating discovery. Counts below are before FAR pruning, so a later FAR closure of an ancestor may remove some of these rows.

| B1 | Nodes | Halt | Cycle | Timeout | Status after extended search |
|---|---:|---:|---:|---:|---|
| 1 | 49551 | 9627 | 36745 | 1197 | Complete candidate |
| 3 | 64226 | 12843 | 47204 | 1610 | Complete candidate |
| 4 | 132701 | 34006 | 86466 | 6921 | Complete candidate |
| 6 | 54376 | 10521 | 39387 | 2293 | Seven diagnostic proofs accepted; two expanded literals proved locally, source gate pending |
| 8 | 62101 | 13936 | 42299 | 3382 | Complete candidate |
| 12 | 46226 | 7582 | 36562 | 233 | Source accepted, consumed |
| 13 | 29426 | 5587 | 22403 | 259 | Complete candidate |
| 15 | 67026 | 13924 | 49641 | 780 | Source accepted, consumed |
| 17 | 79001 | 15085 | 58748 | 2008 | Complete candidate |
| 18 | 167176 | 33962 | 118107 | 8420 | Complete candidate (last row inductive proof) |
| 19 | 99326 | 21143 | 71179 | 3031 | Complete candidate |
| 20 | 167301 | 46146 | 106075 | 8388 | Complete candidate |

All 38,522 initial timeout rows were tested with the baseline two-stack FAR pool, then the remaining rows with extended simulation. Phase-aligned factor automata close hundreds of the remaining rows, often with small automata; the descriptor records a bitset of (depth residue, suffix factor) pairs. The exact exceptional hints are saved in refined_far.py; d2_aligned tries the cheap aligned pool only for D0=2. The two late query branches B1=6 and 18 were expanded (25 children each), with all descendants classified. Four B1=6 rows halt at 6537, 5591, 6537, 5758 live steps; the generator's LATE_HALTS table demands exact replay, not an assumed upper bound.

## Residual rows

The three former residual literal rows now have original-source arbitrary-tail nonhalting proofs. Full-child generation and joining are separate obligations.

```
8,24,11,6,13,13,2,17,15,2,4,0
8,24,11,6,13,13,2,17,15,10,4,0
8,21,11,6,13,13,2,19,3,7,17,0
```

All three remaining rows survive one million live transitions; several exhibit growing tape and long sweep-like behavior. Standard suffix, modular factor-set, run-factor and occurrence-count pools, plus longer alignment through period 16, failed on these three; do not simply repeat them.

## D2/18: growing-prefix binary counter (source accepted)

For the final literal `[8,3,11,18,13,13,2,23,4,18,1,0]`, the return family is A with left stack `0(100)^k101L` and empty right stack, arbitrary finite L, k≥0. Blank entry takes seven steps and has k=0, L=0. The left sweep consumes k copies of 100 at five steps each, then a five-step cap, producing A with left 1L and right `0(101)^(k+1)`. Write L=1^n S, where S starts with zero or is empty. The next n+1 A1 moves and the E right sweep perform binary carry, producing A with left `0 0^n 1 tail(S)`, right `1101(101)^k`. The six-step first right atom and k seven-step right atoms consume the whole right word, transferring 001 blocks onto the left stack; a four-step terminal atom and the identity `1(001)^k=(100)^k1` give the next return with k+1 and tail `0^n 1 tail(S)`. This is a closed all-time argument, not a sampled growth extrapolation. The exact source candidate is Box27D02V18BinaryCounter.lean; it is integrated into the known bank. Original-source Lean gate accepted in run 47775090977; full child join remains separate.

## D2/6: alternating-block return invariant (two literals, source accepted)

For the two rows `[8,3,11,6,13,13,2,23,e,12,19,0]` with e=3 or 4, the state-A family has arbitrary left stack L and right stack 111·1^n·(01)^m, n,m≥0 (nearest first, left includes scanned cell). It is reached in 11 or 13 live steps from blank, with L empty, n=0, m=1. On A1 one move removes the left head and increments n. On A0 (including empty L) the exact B sweep moves through n ones, writing zeros. A and D sweeps transfer m alternating pairs through the left stack and back. The next state-A configuration is of the same family with n'=0, m'=m+1 and a new arbitrary left stack. All boundary atoms avoid F1, the sole halt instruction. The inductive invariant is over all n,m and all left tails, not a finite-prefix observation. See Box27D02V06AlternatingCounter.lean for a source-level formalization, integrated in the known bank. Both literal nonhalting theorems are **source-accepted** in [run 47773817072](https://github.com/FlareZ123/bb6/actions/runs/47773817072), artifact 16039506461 (original-source closure and axiom audit). They are not yet a full D2/6 child Cover.

## D2/20: new complete computational candidate using a return-language monoid

The last literal `[8,6,11,20,13,13,2,17,15,22,4,0]` has a closed two-sided FAR certificate with **15 left states, 43 right states and 729 joint states**. Its F1 transition is halt, and the closed reachability set never includes F1. The source checker must still accept the certificate and the complete child partition. First full generation run 47772005139 found an additional **partial-cylinder** obstruction (not a failure of the 729-state certificate): [8,22,11,20,13,13,2,15,4,-1,6,5]. A new aligned factor descriptor af(3,13,False) closes that partial table with 106/4010 stack states and 8219 joint states. A sound fallback now splits an unresolved partial table on an unfilled slot, rather than aborting before testing its exact completions. Such a split is never emitted as a last-query witness.

Discovery: the blank-left A return sequence begins empty, 1, 101, 1101, 10101, 11011, 101101, 1101001, 1010101. Infer a small DFA from suffix signatures of the first 30,000 return words (signature of a prefix = observed continuations of length at most eight). The seven live state representatives are empty, 1, 10, 11, 110, 1101, 11010. The inferred complete transition table, with dead state 7, is

```
0: 7 1
1: 2 3
2: 7 1
3: 4 7
4: 7 5
5: 6 1
6: 2 3
7: 7 7
```

All observed return words are accepted by final states 0,1,5. This is finite evidence only. Crucially, one need not prove that the return grammar is correct: use the **entire induced DFA transformation** of each near-to-far stack word, with a two-bit suffix and blank flag, as the abstract stack descriptor. If T_b is the single-symbol state map and f the current word map, pushing b updates to f∘T_b. Existing exact FAR learning saturates push/pop edges and joint machine states independently of the grammar's acceptance condition. Width 0 and 1 fail; width 2 yields the closed certificate above. The descriptor and exact literal hint are tracked in `return_monoid.py` and `refined_far.py`. This is a new reusable route to descriptors when factor/phase heuristics lose grammar-state correlations. It is not a claim that the sampled regular return language is the exact orbit.

## Source gate

Use workflow agent49-box27-sharded-child.yml with target 02vXX and an appropriate shard count. D0=2 prefix is Box27Orbit02VXX; parent literal is [8,-1,11,B1,13,13,2,-1,-1,-1,-1,-1]. D2/12 and D2/15 sharded gates **source-accepted** in runs [47768417896](https://github.com/FlareZ123/bb6/actions/runs/47768417896) and [47768425167](https://github.com/FlareZ123/bb6/actions/runs/47768425167), artifacts 16038301886 and 16038320832. Both were consumed, together with D16/17, in the **accepted Canonical110** successor [run 47772239106](https://github.com/FlareZ123/bb6/actions/runs/47772239106), artifact 16039776166. This is an inner Box27 decrement, not a global canonical decrement. The other eight complete candidates, including the newly closed D2/20, are ready for targeted hosted gates. Do not start nine fresh full-tree searches simply to duplicate the census.

Important: the compiler shards all originate from one generated source snapshot and verify exact part source hashes; the final join imports all dependency-closed part objects and checks the full original-source bound and transitive axiom audit. Only a successful final join accepts the child.

## Additional accepted return theorems (2026-12-07 08:26 UTC)

- D2/6 [8,23,11,6,13,13,2,19,3,5,17,0]: `Box27D02V06FourPhase.lean`, accepted run 47777388103. A, left 00, right 100·1110·(11101110)^k·(11110)^b·1 returns in 135+62k+36b live steps with both k,b incremented.
- D2/6 [8,21,11,6,13,13,2,20,3,8,19,0]: `Box27D02V06NestedEight.lean`, accepted run 47779144491. Structural restoration induction and bounded induction on the number of eight-runs certify arbitrary words of two/eight-runs, including adjacent eights. Two positive return phases alternately insert a four-run and replace it with an eight-run. No finite-growth inference.
- Expanded D2/20 [8,0,11,20,13,13,2,13,22,4,23,5]: `Box27D02V20QuinaryCounter.lean`, accepted run 47779840606, artifact 16041734391. Five digits 000,100,101,010,110; optional short terminal digit 1; arbitrary carry depth is handled by induction and a triple-erasure sweep. The other expanded obstruction [8,4,11,20,13,13,2,11,24,0,15,23] halts after 4773 live transitions. Both are now in the generator. Whole D2/20 join remains unaccepted; new sharded gate dispatched after 9040bed5.

## D2/6 E1=7 exponential return: source accepted

For [8,21,11,6,13,13,2,19,3,7,17,0], set P=1100110, Q=1110, with words nearest-first. Write C(a,b) for state C, empty left stack, right P^(a+1) Q^b P1. The blank entry is C(1,1) after 244 live steps. A new arbitrary-tail inductive proof shows the return C(a,b) → C(a+1,b+2^a), with exact positive live cost 13·4^a+191·2^a+26·2^a·b−13.

The inner rule is F with left 0101100 L and right 0110 P^a Q^b P1, returning to F with left 0101101 L and right 0110 P^a Q^(b+2^a) P1. It costs V(a,b)−34 where V(a,b)=13·4^a+191·2^a+26·2^a·b. A 31-step entry, rightward scans (27/P, 8/Q), 121-step cap, and 18-step Q restorations produce a pending-P stack and b+1 Q blocks. Process the pending P blocks in order: when i have been emitted, the next nested call inserts 2^i Q blocks, then emits P in 7 steps. Strong induction on a proves every call finite and live; the exact cost follows from V(a+1,b)=V(a,b)+V(a,b+2^a). The outer 42-step entry instead of 31, 7-step final cap and 3-step exit give the stated return cost. The previous 28 samples are no longer the basis of the claim.

The proof body in Box27D02V06Exponential.lean was checked locally using Lean 4.36.0-rc2 with exact copied Z0/run0/sweepR definitions; standard axioms only. It imports the original Box27ReturnInvariant for the actual source-level NeverHalts theorem. The original-source Lean closure and axiom gate passed in [run 47785008056](https://github.com/FlareZ123/bb6/actions/runs/47785008056), on source commit 0de3958685a70b27d75558d64a42a2a9b81d1f8b. This accepts the literal NeverHalts theorem, not the full child.

## D2/6 E1=2 or 10: arbitrary A0 return (source accepted)

For [8,24,11,6,13,13,2,17,15,e,4,0], e=2 or 10, every A0 configuration on arbitrary finite tape returns positively to A0. The B right scan stops at the next zero or blank, then C enters D with right stack 01R. D and E consume left pairs 10, pushing the same pairs onto the right. When D sees zero, its right turn enters A on a word (10)^k0R; A1 always enters F0, which writes 1 and moves right to A. This finite pair scan reaches A0. If the left pair is 11, E1 returns directly to A0 for e=2, or via a two-step C0,D0 detour for e=10. A finite left stack bounds the D/E scan. Blank A0 therefore lies in a universal positive-return invariant. No empirical orbit grammar or long simulation is required. The source candidate Box27D02V06SafeSweep.lean has a local Lean check of the exact transition/induction body against the copied run model; the hosted original-source theorem and axiom audit passed in [run 47786308312](https://github.com/FlareZ123/bb6/actions/runs/47786308312), source commit 06936fde815168f345de9e61e2d598255f033d1b. Both variants are accepted. All seven D2/6 diagnostic literal proofs now feed the dynamic bank in exact row order; a complete sharded child gate remains required.

## D2/6 expanded E1=halt, F0=3 or 4: unary doubling (source accepted)

The full-child generator (run 47786560833) exposed precisely two additional complete literals, [8,3,11,6,13,13,2,19,23,0,f,12] with f=3 or 4. They were not in the original diagnostic roster, because an unresolved partial cylinder was split. The new proof Box27D02V06Doubling.lean establishes an arbitrary-tail rule: A with left 0L and right 1^(a+3)(01)^m returns to A with left 1L and right 1^(a+3)(01)^(m+2^a). The initial phase (cost a+14+10m, or two extra moves for f=4) converts the surplus a unary ones to a left prefix 0^a1L, restoring three right ones and increasing m by one. Restore the pending zeros in order, applying the already proved nested rule i for i=0,...,a−1; after each nested return, A1 transfers one bit to the right. Strong induction on a gives the exact pair increment. Starting from blank, the first front (a,m)=(0,1) occurs at step 11 or 13; front returns map (a,m) to (a+1,m+2^a). In particular the pair count doubles at each actual front. The full transition/induction body passed local Lean 4.36.0-rc2 with standard axioms only, using the copied exact run model. The original-source Lean and axiom gate passed in [run 47789304335](https://github.com/FlareZ123/bb6/actions/runs/47789304335), source commit 3034e1cc9b48b7382eb671ae0e15c3683310e3ad. Both literal proofs are accepted and integrated into the dynamic bank; full-child acceptance remains separate.

## Monotone accepted successor

Canonical110 was reduced to **Canonical108** using the accepted D16/8 and D16/18 child roots, original-source run 47775564970, artifact 16040129111. Five complete child obligations eliminated since Canonical113; no global decrement is asserted.
