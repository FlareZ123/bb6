# OneRE/1LA row 39: exact nonhalting theorem (accepted)

Literal `1RB0LD1RC1LF0RD1RE1LB0RE1LA1RC---0LA`, hole F0. This was the last unresolved mathematical row in the frozen 104-row 1LA hard roster after row 60's proof. **Now resolved.** Original-source CI [47888691662](https://github.com/FlareZ123/bb6/actions/runs/47888691662), source `935b77b0dccdaa1221c7e786e87510339ecdbd4a`, **success**. Artifact 16090647190 SHA256 `9835d0f19b1708c8fc3f94d00a27908816231a3713afe58090d62623bce8592d`. Exports `BB6.Agent32R39Machine.never` and `BB6.Agent32Raw30OneREOneLALeaf.R39.cover : Cover (WeightedBound 24000000) table` for the exact literal. Thus all 25 compatible completions are nonhalting. No parent/global decrement until accepted receiving Cover.

The earlier conditional reduction below is retained as historical mathematical context. [Affine epoch proof](OneREOneLAR39AffineEpoch.md) gives the all-parameter theorem.

Let L be the nearest-first tape strictly left of the head, R the nearest-first residual right word; both are implicitly zero padded. X(L,R) denotes A with head/right 00R, C(L,R) denotes C with head/right R, T(L,R) denotes A with head/right 1R. The initial blank is X([],[]). The following rules hold for arbitrary untouched tails. Each count is a count of defined primitive transitions.

| phase | consumed side/prefix | result | cost |
|---|---|---|---:|
| X | — | C(11L,R) | 2 |
| C | R=11V | C(11L,V) | 2 |
| C | R=001V | C(111L,V) | 5 |
| C | R=011V | C(100L,V) | 3 |
| C | R=010V | X(L,1V) | 6 |
| C | R=10V | T(L,1V) | 2 |
| C | R=000V | T(1L,1V) | 5 |
| T | L=11U | T(U,01R) | 6 |
| T | L=10U | X(U,1R) | 6 |
| T | L=001U | T(U,011R) | 11 |
| T | L=000U | X(U,11R) | 11 |
| T | L=0111U | T(U,0110R) | 4 |
| T | L=0110U | X(U,110R) | 4 |
| T | L=010U | F0 query after 3 steps | 3 |

The exact source `Raw30OneREOneLAR39Macro.lean` proves raw_sound, mstep_none (the missing case iff T and padded left prefix 010), arbitrary_of_closed, and never_of_closed, against the original partial-table semantics. Source gate [47855133454](https://github.com/FlareZ123/bb6/actions/runs/47855133454), source 8f586875dc51f8f2a94684f25e756bd42f2fe7ab, **success**. It accepts a hypothesis P containing X([],[]) and closed under the positive macro step; P itself is unresolved. This removes the need to rediscover or verify primitive kernels in subsequent work.

## Research observations and dead ends

The exact macro simulator completed two million macros with no dangerous case in the sampled authentic orbit; this is only bounded evidence. X left words usually consist of even one-runs (often length >=4) separated by one or two zeros, but an odd leading one-run occurs (e.g. macro 1474: 1 00 1^70 00 1^48 00 1^4). So an invariant claiming all X one-runs even is false. C appends 11 or 111, or inserts 100; T removes variable-length left prefixes and pushes 01/011/0110 to the right. A T exit can expose the second zero of a gap, so one-sided absence of a singleton after a one-zero gap is not by itself inductive. The relevant correlation involves right tokens and left run lengths.

A pushdown abstraction was tried with exact right stack and a finite left DFA. Reverse left-parser acceptance used seven forward parser states with transitions (on 0,1): [(2,1),(0,0),(3,4),(0,0),(6,5),(0,0),(6,6)], zero-tail accepting [0,1,2,3,5]. The reverse DFA had eleven states. It admits spurious unsafe paths through nondeterministic left pops; product with exact top prefixes through 8 bits, and run length/parity/top-run descriptors, did not close. Weighted backward pushdown saturation with witness-guided exact-left-singleton trie refinement postponed the shortest spurious counterexample from 8 to >1800 macro steps as DFA size grew >343. This is not a proof, and further blind growth is unlikely to be the best use of compute. Witnesses commonly jumped from a long leading 1-run to an abstractly possible short tail during a T/11 pop. Prefer a sweep-level arithmetic grammar relating the length of the right (01)^k prefix to the left run, or a more expressive inductive relation, rather than retreading the same finite-prefix search.

A prospective approach is to collapse C scans and T sweeps into exact X-to-X transformations. T consumes pairs of ones and emits 01, consumes 001 and emits 011, or consumes 0111 and emits 0110; all except the finite end cases strictly reduce the respective scanned finite tape. Prove a grammar or well-founded recursive transducer on those packets, explicitly including the odd leading X cases. No receiver Cover or global decrement is claimed for row39.
