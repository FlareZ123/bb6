# D18V8: exact radix-counter hard leaves

**Current source status.** For the Raw10 rectangle-33 child fixing D0=18 and E0=8, the previous direct classification recorded 44 hard exact/partial rows. Nineteen have generated run-summary candidates in `d18-candidate-parameters.json`; the other 25 are indexed here by the order of its `"8"."missing"` roster. The first 22 are **original-source accepted** in [run 47745856265](https://github.com/FlareZ123/bb6/actions/runs/47745856265), source revision `6ace7b2d0525bc2f08b4e284b46bd0fa9aad5aa5`, with the exact `compatible_never` theorem and standard-axiom audit. These cover 18 exact tables and four pairwise-disjoint two-hole tables (625 completions each), a total of 2,518 distinct encoded tables. The last three are also **original-source accepted** in [run 47746628272](https://github.com/FlareZ123/bb6/actions/runs/47746628272), revision `8da5d3ca737a834ce7c382966be2961b28029366`. Together the 25 records cover 2,521 distinct tables. The complete child Cover is not yet accepted. No canonical residual count change or exact BB(6) value follows.

## Radix-four invariant (m0–m21)

Write streams nearest to farthest. A phase P(e,k,w) has state A or E (according to e), scanned bit zero, left tape 1^(3k) followed by zeros, and right tape encoding a finite list w of digits (a,b) as ab0 followed by zeros. The digit value is a+2b. The blank is P(A,0,[]). An empty list is identical to one zero digit, by the zero extension of the tape.

For every allowed variant, the following are exact primitive-step identities, universally quantified over the unread right tail.

| Input digit | Successor | Primitive moves |
|---|---|---:|
| (0,b) | P(E,0,0^k ++ (1,b)::w) | 3+c k+1 |
| (1,0) | P(E,0,0^k ++ (0,1)::w) | p+c k+1 |
| (1,1) | P(q,k+1,w) | 3 |

Here 0 denotes the zero **digit**, q is the state reached by F1, c is the cost of clearing three unary bits, and p is the prelude cost for digit (1,0). All constants are defined in the checked module `Box33D18V8Radix.lean`. In the first two cases a finite 3- or p-step prelude reaches D scanning the left run, with right prefix 0 followed by the updated digit. For variants with D1=13 the D sweep clears one bit per move; D1=17 or 1 uses a three-state clearing cycle. D1=12 uses a three-move excursion per bit (D1→C0→A1→D), so c=9 rather than 3. In every case the right prefix zero is preserved, and arbitrary exterior tails are allowed. D0 then returns to E0 at the original left boundary. Carry extends the left run by exactly three ones.

`clearBlock`, `clearMany`, `pre0`, `pre10`, `carry0`, `carry10`, and `carry11` prove the finite primitive identities. `progress` guarantees a positive successor for every finite digit word, including its implicit zero extension. Strong induction on a hypothetical finite halt time proves `neverBlank`. The bridge `compatible_never` projects the actual BB6Coverage primitive machine and uses the exact `Box17.decode` table mapping. For the four partial tables (m7,m8,m11,m12), arbitrary callbacks at A1 and E1 never affect these identities; hence all 25^2 completions are covered. No simulation horizon bounds the carry length.

Accepted exact source: [Box33D18V8Radix.lean](Box33D18V8Radix.lean). [Source artifact 16027188515](https://github.com/FlareZ123/bb6/actions/runs/47745856265/artifacts/16027188515) and [compiled closure 16027911882](https://github.com/FlareZ123/bb6/actions/runs/47745856265/artifacts/16027911882) preserve the audited run; source is durable in Git.

## Last three records (source accepted)

m22 uses the same radix-four digits but the left carry consists of repeated 101 packets rather than 111. D1→C0→A1→D clears each packet in exactly three moves. The prelude for (1,0) costs five; the carry still costs three. m23/m24 use low bit b and ternary digits 00,01,10. Low bit 0 toggles to 1 in four moves; low bit 1 enters the carry phase with a left pair 11 in six. Every leading ternary digit 10 consumes two moves and grows the left 11 run by one pair; the first 00/01 digit is updated to 01/10 in three moves, then D clears 2(k+1) left bits and exits in one. In either variant a finite digit list always has a zero extension. The initial audit identified a stream-repetition rewrite failure; corrected source compiled with the standard-axiom audit in run 47746628272.

## Receiver

All 25 previously missing roster entries are registered in `replay_direct.py` using their full encoded vectors and corresponding proved variants. The 19 generated run-summary candidates must still be compiled and consumed by the exact tree before claiming the 25^6-completion child bound. No new published-result entry is warranted until that receiving gate passes.
