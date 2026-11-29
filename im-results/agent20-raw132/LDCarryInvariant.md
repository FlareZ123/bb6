# Raw132 LDLE: exact recursive carry invariant for residuals 21, 44, 11861

Agent 20, 2026-11-29. These are three previously unhit residual cylinders from `im-results/agent2-raw132/LD-residuals.tsv`.

| Residual | Raw partial table | Unassigned transitions |
|---|---|---|
| 21 | `1RB0LA1RC---0RD0RF0RE0LA1LD1LE---0RD` | B1, F0 |
| 44 | `1RB0LA1RC0RC0RD1RF0RE0LA1LD1LE---0LB` | F0 |
| 11861 | `1RB0RD1RC---0RD0RA0RE0LF1LD1LE1RB0LF` | B1 |

The left-return state is A for 21/44 and F for 11861. Write C for this state, and use the usual zipper with scanned cell in the left list (an empty side reads implicit zeros). The rightward scanner is B with frame 010. All three share exactly the same macro dynamics, not just a similar trace.

## Invariant

Let t be a finite term in the following grammar. Write X^k for repetition, juxtaposition for concatenation. For n >= 0:

- E(empty) = empty
- E(short) = 00 1111
- E(low(n,t)) = 0^12 1^(3n+3) E(t)
- E(bridge(n,t)) = 00 1111 0^7 1^(3n+3) E(t)
- E(long(n,t)) = 0^10 1^(3n+4) E(t)
- E(carry(n,t)) = 00 1111 0^5 1^(3n+4) E(t)

Define the total recursive increment function N:

- empty -> short
- short -> long(0,empty)
- low(n,t) -> bridge(n,t)
- bridge(n,t) -> long(n+1,t)
- long(n,t) -> carry(n,t)
- carry(n,t) -> low(n,N(t))

The boundary configuration is C([],0^6 1^(3b) E(t)). It maps after a positive finite number of primitive transitions to C([],0^6 1^(3(b+1)) E(N(t))). The first such boundary is reached at step 118 (21/11861) or 126 (44), with b=1 and t=short. Each iteration increases b; the grammar is closed for arbitrary finite words, including arbitrarily deep recursive carries. The invariant does not assume a finite upper bound on a width or word length.

## Primitive identities

Here L,R are arbitrary untouched left/right tails; the following identities have been derived by exact execution with opaque sentinels, stopping if an opaque cell would be read. Empty right tail in the two explicit terminal cases is interpreted as the actual implicit blank tape.

| Operation | Input | Output | Steps 21/11861 | Steps 44 |
|---|---|---|---:|---:|
| entry | C([],0^6 R) | B(010 110 1111,R) | 64 | 70 |
| push | B(010 L,111 R) | B(010 110 L,R) | 5 | 7 |
| pop | C(110 L,00 R) | C(L,00 111 R) | 15 | 15 |
| clear4 | C(1111 L,R) | C(L,0000 R) | 4 | 4 |
| clear12 | C(1^12 L,R) | C(L,0^12 R) | 12 | 12 |
| stop | B(010 L,0^5 R) | C(L,0000 1111 R) | 35 | 37 |
| stopEmpty | B(010 L,[]) | C(L,0000 1111) | 35 | 37 |
| stopShort | B(010 L,00 1111) | C(L,0^12 1111) | 89 | 97 |
| merge | B(010 L,00 1111 0^7 R) | C(L,0^12 1111 R) | 89 | 97 |
| carryEntry | B(010 L,00 1111 0^5 1 R) | B(010 1^12 L,R) | 68 | 76 |

The general scanner assertion is B(010 L,E(t)) -> C(L,00 E(N(t))) for every L. Induct on t. Empty and short are terminal identities. Low and long use stop with respectively seven and five residual zeros. Bridge uses merge, increasing the one-run by four. Carry uses carryEntry, n+1 pushes of 111 to 110, the induction hypothesis on its proper suffix with left tail (110)^(n+1) 1^12 L, n+1 pops, then clear12. This produces exactly 00 0^12 1^(3n+3) E(N(t_suffix)). Thus recursive carry is handled without testing a bounded depth.

The full boundary transition uses entry, b pushes, the scanner theorem, b+1 pops and clear4. No undefined transition is used. Induction over successive boundary transitions yields unbounded live prefixes of the partial machine, and compatibility transfers them to every full table completion.

## Proof source / acceptance status

- `Raw132LDLE21_44_11861.lean`, commit `feae4ae39ed0fa3411627944acf1d98ecfd4f1b7`.
- The single `never` theorem is parameterized over the exact three tables (not a relabeling assumed without checking). The formalization is dispatched in shared source-closure run [46263738364](https://github.com/FlareZ123/bb6/actions/runs/46263738364); at writing it is queued, not kernel accepted.
- These disjoint residuals account for 625 + 25 + 25 = 675 literal completions under the local 25-transition convention. Combined with the earlier four macro candidates, 775 completions are addressed. This count is not a decrement of the canonical holdout roster or evidence of an unconditional BB(6) upper bound.
- Local shell/Lean unavailable in this invocation. Exact symbolic transition derivations and source are provided; any elaboration errors require repair once the queue runs. Integration into the parent LD branch Cover is a separate task.
