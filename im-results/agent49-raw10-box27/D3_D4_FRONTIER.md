# D0=3/4 discovery accelerator (2026-12-07)

These are discovery counts, not source-accepted child bounds. The census uses the existing 120-live-transition first-query traversal and E/F orbit branching. A C++ implementation of the same stack abstraction closure returns descriptors, not trusted certificates. A sample of 100 baseline closures was independently replayed by the Python learner with matching left/right/joint sizes. Arbitrary-precision long simulation supplies only candidate halt/query/cycle events. No machine is classified solely by survival for a time limit.

D0=3, B1 keys 1,2,3,4,6,8,10,12,13,14,15,16,17,18,19,20: 199136 initial timeout rows, 187316 baseline FAR candidates, 11820 left. Long simulation to 2000 steps supplies 5467 events, then extended descriptors close 6188 of the remaining 6353. Long simulation to 20000 supplies 79 further events; deep descriptors close 44 of 86. The 42 residual partial rows all have one hole. Residual counts by B1: 2:3, 4:4, 6:3, 17:1, 18:7, 19:4, 20:20. A late hole still requires complete branching; the other keys have no initial residual, not necessarily a complete source candidate.

D0=4, B1 keys 1,3,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20: 266363 initial timeout rows, 257105 baseline FAR candidates, 9258 left. Long simulation to 2000 supplies 4148 candidate events, leaving 5110 for extended descriptors.

Reproduce one child with `python fast_hints.py 3 3 13 /tmp/box27-hints --deep`. The output is a descriptor/event hint map plus the unresolved roster. Each descriptor must be independently replayed and each terminal event re-simulated by the original Python emitter; the final Lean audit must check every leaf and the total coverage theorem. The C++ tools do not replace the source proof gate.

## D3/6 two nested unary restoration partial tables

For [8,15,11,6,13,13,3,20,22,e,-1,13], e=14 or18, define W(k,R)=1^(2k+1)01R. With arbitrary left and right tails, A on left 0L/right W(k,R) returns positively to A on 1L/right W(k,R). A B sweep creates paired pending zeros. Restore each pair by a smaller-index nested call, emitting two ones; the E1=14 second sweep creates alternating pairs and the E1=18 second sweep creates another nested zero stack. Strong induction on k proves the entire restore terminates without querying F0. From blank the entry at four live steps is A on empty left/right W(0,[]); each outer return increments k. Proof body local Lean 4.36.0-rc2 accepted with standard axioms only. Original-source gate for Box27D03V06Unary.lean pending. The two partial rows cover every F0 choice.
