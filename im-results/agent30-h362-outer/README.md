# H362: counted outer-frontier identities (not a verdict)

Live selected literal `1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB`, advisory Raw133, H362/1. This is a different target from legacy Raw44-304. Agent10 owns the six-hole A1=0LD receiving lane; these lemmas attack only the exact H362 terminal obligation, not its parent. The pinned upstream [segmented reduction](https://github.com/google-deepmind/cryptids/blob/272ee417001e81d245a497d6b3ceb1e8ecd0a380/BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LD_1RCHHH_0RD0RE_1LE0RF_0LA0LD_1RD0RB/Proof.lean) gives an internal zero-run era engine, a left DFA, and a decreasing measure up to a possible halt. It does NOT prove terminal avoidance. Its anchor states C0/C1/A0 correspond to target D0/D1/B0.

New counted long-block outer identities are in H362Outer.lean, locally compiled with Lean 4.36.0-rc2 against a structural subset of SweepPumping; original-source closure is submitted separately. Use P=10, left words near-first with scanned zero excluded, right side blank unless specified. The blank seed is D0(011,empty) after 3 primitive steps. Arbitrary far-left tail T is retained exactly (not a simulated sample). Table:

| Left input | Left output | primitive steps |
|---|---|---:|
| P^a 11 T | P^(a+2) T | 4a+6 |
| P^a 100 P^c 1111 T | 0 1^(2a+3) 00 P^(c+2) T | 6a+8c+23 |
| 0 1111 T | 0100 P^2 T | 17 |
| 0100 P^c 1111 T | 100100 P^(c+2) T | 8c+22 |
| P^a 100100 P^c 1111 T | P^(a+1) 100100 P^(c+2) T | 4a+8c+26 |
| P^a 1 followed by three explicit zero pads | 0 1^(2a+6) | 6a+15 |

The common bridge from D0(0 P^c 1111 T, R) to D1(P^(c+2) T, 1R) costs 8c+13 steps for arbitrary R. D1 with right starting 11 reaches B1 in two steps, then the partial run fails on the third query. This is the exact hole boundary, not a universal halting claim for all completions. The terminalAlt rule explicitly requires the three zero pads in the finite-word representation; use padding-equivalence transport when applying it to implicit blanks.

## Root-only structure and remaining cases

The upstream stepIntZ/stepA0ZGo engine, transcribed in era.py, yields many empty-right D0 eras. A sample of 12,199 returned left words exhibits the block grammar (optional leading 0), followed by blocks P^a 1^b separated by 00, with odd b in non-final blocks. In the first 5,000 returned words, each final b was even or one. This is a finite observation, not an invariant. The new rules explain the high-unary phases directly, reduce b by 2 or 4, and supply exact clocks; short-block interactions (notably b=1 or 3 in a following block) remain.

Counterexamples to using a coarse grammar as an all-time proof: source hub-DFA-valid prepared L=011011 reaches the two-zero halt gate in the internal engine. Prepared L=0100100101 has the broad block grammar with final b=1, but returns L=01000100101010101, with a triple-zero separator. Neither is claimed reachable from blank. Thus finer correlated constraints are needed. Asymmetric P-automaton attempts with one side exact, the other finite windows or RLE including alternating-length parity, and upstream left-DFA guards did not close; abstract halt/overflow is not a verdict. Do not repeat these unchanged.

The next useful mathematical target is the short-run carry transducer (especially adjacent exhausted blocks and the second block's b=1/3 cases). A full root-closed grammar, together with the upstream era decrease or a counted rule bank, would imply nonhalting. No Cover, no exact H362 decision, no global decrement.

## Subsequent counted accelerations
Let P=10 and Q=01, near-first words. The new `ordinaryMany` converts P^a 1^(2k) T to P^(a+2k) T in 4ak+4k²+2k primitive steps. The new `doubleSingletonMany` converts P^a 100100 P^c 1^(4k) T to P^(a+k) 100100 P^(c+2k) T in 4ak+8ck+10k²+16k steps.
For an arbitrary right stack R, `short1Carry` maps D0(0 P^c 100 T,R) to D0(0 T,Q^c 001 R) in 2c+3 steps; `short3Carry` maps D0(0 P^c 11100 T,R) to D0(0 T,Q^(c+2) 1 R) in 6c+9 steps. `mixedShortChain` composes any finite list of these two kinds in one exact pass; costs add and the output stack is fully specified. This covers the previously missing arbitrary short-record carry traversal, **not** the subsequent discharge, which may still reach B1.
Local Lean 4.36.0-rc2 compilation succeeded for all modules against a structural SweepPumping subset. Original-source CI jobs [outer](https://github.com/FlareZ123/bb6/actions/runs/47900188380), [iteration](https://github.com/FlareZ123/bb6/actions/runs/47900351662), [short-three](https://github.com/FlareZ123/bb6/actions/runs/47900471490), [mixed](https://github.com/FlareZ123/bb6/actions/runs/47900530602) were queued at handoff; check actual results before source acceptance.

## First discharge rules
`H362Discharge.lean` (ed4169e1cb88d092c890766bcb96b9575ef29951), locally compiled with standard axioms only: D1(L,Q^n 001 R) -> D0(P^(n+1)L,1R) in 2n+2 steps, and D1(L,Q^n 1 Q^(m+1)1R) -> D0(1^(2m+1)00 P^n L,0R) in 2n+4m+5 steps. These start the exact discharge analysis and complement mixedShortChain; not a complete closure. Original-source check still needed.
