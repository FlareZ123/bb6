# RA5388: all-completion nonhalting by a modular regular invariant

**Original-source kernel theorem (local Lean 4.36.0-rc2):** every completion of the single missing B1 transition of `1RB0RC_1RC---_0RD1RA_1LD1LE_1LF0RA_0LA0LF` is nonhalting from the blank tape. This is frozen E10RA residual 5388, not a new community-roster verdict. The primitive table, exact positive return macros, and finite inductive stack-language closure are all given below. The earlier JavaScript certificate is retained as discovery evidence; the independent exact-list Lean proof below closes the local one-hole family. Parent Cover assembly remains outstanding.

## Sections and exact primitive macros

Write E(L,n) for state E with left word L (head included, nearest cell first, followed by infinitely many zeros) and right word 1^n followed by infinitely many zeros. All macros preserve n>=4 except for a temporary E1 section with right length 3, explicitly consumed in the same macro. Let P=01, k=floor(n/2), and define
- G_n(W)=P^(k-1) 0 W for odd n;
- G_n(W)=001 P^(k-1) 0 W for even n.

All concatenations below are literal binary tape words, and V is an arbitrary untouched finite suffix with blank continuation. Exact primitive rules:

| Initial left word | Final section or escape | Primitive cost |
| --- | --- | --- |
| 000 V | E(G_n(111 V),4) | n+10 odd; n+20 even |
| 001 V | E(00 V,n+1) | 5 |
| 0101 0^z 1 V | E(V,n+5+z) | 9+z |
| 0101 0^infinity | D0 escapes indefinitely to the left | 5+3 moves reach the blank-left sweep |
| 1 V | E(G_n(0 V),4) | n+6 odd; n+16 even |

The last row starts at E1; the others start at E0. The blank tape reaches the exact zipper E(00,4) in 15 transitions (equivalent to E(0,4) as a tape). All listed finite macros avoid B1, including the internal E1 return.

### Arbitrary-length derivation

The fundamental right sweep begins in A scanning the first 1 of a solid run of n ones, with W immediately to the left. A1/C1 pairs convert successive 11 into 01. For odd n=2k+1, after k pairs, A1 and C0 are followed by D0,D0,D0,D1. The last D1 moves to E on a zero; the left word is P^(k-1)0W and the right word is 1111. Cost n+5. For even n=2k, after k pairs the trace A0,B0,C0,D0,D0,D1 reaches E1 with left word 11P^(k-1)0W and right word 111. Cost n+6. One E1 step clears its head, followed by the odd n=3 sweep (cost 8), giving 001P^(k-1)0W and right length 4. Total cost n+15. B0 is guaranteed on the even sweep because it is beyond the solid run.

For the 000V row, E0,F0,A0,B0,C1 are five initial moves, writing 111V immediately behind the A right sweep. For 1V, E1 is the single initial move, writing 0V behind that sweep. For 001V, E0,F0,A1,C0,D1 gives the stated return. For 0101 followed by z zeros and a 1, the trace E0,F1,F0,A1,C0 reaches D on the erased first 1. D0 fills three erased cells plus z zeros, and D1 reaches the remaining left suffix V. The contiguous right run gains 5+z ones. If the suffix has no 1 at all, D0 continues left over blanks forever. Every B occurrence in these derivations reads a known zero.

## Why the dangerous left prefixes cannot occur

The dangerous E0 prefixes are 011 and 0100 (including their blank-ended variants 01$ and 010$). Here $ represents the indefinitely blank left suffix. The remaining E0 forms are exactly 000, 001, 0101, with virtual blank zeros supplied when necessary. E1 needs no additional left restriction.

Retain n modulo 6 as the finite control, E_r for head zero and U_r for head one. For a sweep, k-1 modulo 3 is floor(r/2)-1 modulo 3. Thus the prefix P^(k-1) can be overapproximated by a regular push loop constrained to this residue. This intentionally permits zero copies when the required residue is zero, even though some corresponding concrete n require at least three copies. The D return updates the residue by 5+z; the 001 return by 1. The right sweep resets the residue to 4. The finite control and stack rules implement exactly these rewrites (with the indicated overapproximation), including explicit blank-padding rules in read subcontrols. A D escape need not have any next E-section.

The standalone [certificate checker](ra5388-section-certificate.js) constructs a finite epsilon-NFA on stack words with one accepting state. Its initial accepted stack is E4:0$. For every pushdown rule p,a -> q,w and every automaton state s reachable from p by a, including epsilon moves, it checks that s is also reachable from q by w. Consequently any accepting path for aV from p gives an accepting path for wV from q. This is a direct finite induction certificate; correctness does not depend on saturation computing the exact reachable set. Finally, it checks that no accepting path from any E_r starts with 1, 011, 0100, 01$, or 010$, and none from U_r starts with 0 or $. These tests use graph reachability after reading the prefix, not enumeration of bounded-length stacks.

Reproduction: `node im-results/agent4-raw56-root-pilot/ra5388-section-certificate.js`.

Executed output: 312 pushdown rules, 17 saturation iterations, 281 NFA edges, 193 applicable closure obligations, 42 forbidden-prefix checks, 12,700 independent literal primitive macro comparisons (n=4..28 and all binary suffixes of length 0..6), exact blank entry at step 15. The finite comparisons are regression tests, not the all-length proof; the sweep derivation and finite inductive certificate supply the unbounded argument. No missing-transition access was observed or is allowed by the derived invariant.

By induction on section returns, all reachable sections belong to this regular overapproximation. Either a D escape occurs, or the positive-cost macros supply arbitrarily long defined primitive prefixes. In both cases no completion can reach its B1 hole and no other transition halts.

## Accepted local original-source proof

[Raw56RA5388DFA.lean](Raw56RA5388DFA.lean) encodes the 33-state reverse DFA; state 0 absorbs additional trailing blank zeros. Its read operation folds the nearest-first finite left word from its distant end. The period identities `pair^5 = pair^2` and `zero^11 = zero^5` are verified by kernel `decide` on every state. Consequently the grow obligations require only k=0..4, and scan only k=0..10; strong induction reducing k by 3 or 6 proves closure for all lengths. The forbidden-prefix implications are proved on every state and residue. No automata-generation or minimization correctness assumption is imported.

[Raw56RA5388Exact.lean](Raw56RA5388Exact.lean) proves literal primitive sweep identities via `SweepPumping.sweepR`, `sweepL`, `rotate`, and `join0`. Unlike the earlier unaccepted `Raw56RA5388.lean` candidate, this implementation requires no `RunStack` or `ZEq` layer: it proves the three short blank-left cases directly and retains exact finite lists. `Inv` includes a D-state all-zero-left escape, whose single-step successor remains in the invariant. `advance` gives a positive-cost live successor; `arbitrary` obtains arbitrarily long defined partial-machine runs from the exact step-15 blank entry; `never` transports the runs to every compatible original machine using `zrun_sound`. The exported theorem is `BB6.Agent4Raw56.RA5388Exact.cover_never : Cover NeverHalts BB6.Agent4Raw56.RA5388Exact.p`.

Both modules compiled locally in Lean 4.36.0-rc2 against the existing original-source artifact 15314498291 (ZIP SHA256 `130bc2410dd91f4a7762411a44566e4bbf149a23550d2fed643d2d4575f14e55`). Local source Git blob hashes `ea38fb972deb60d28f9f0065cdca5318695daac3` and `e3bf821d66deb7d232929722fcd66c37bbb7a630`; SHA256 `57531ea161f0fca147de94f6f3bd165c8037bb7ae5049e7fa56854aa57e9df0d` and `ce5c34069c56465aea5cd6cb56c826b9a826d7616c8964cf78599d075d1a6ffb`. `advance`, `arbitrary`, `never`, `cover_never` and all DFA closure declarations print only `[propext, Classical.choice, Quot.sound]`. Sweep identities print `[propext, Quot.sound]`. No `sorryAx`, `native_decide`, or nonstandard oracle.

Reproduce with the artifact extracted into BASE, current directory containing these two Lean files, and `LEAN_PATH=.:$BASE`: `lean -o Raw56RA5388DFA.olean Raw56RA5388DFA.lean` then `lean -o Raw56RA5388Exact.olean Raw56RA5388Exact.lean`.

The exact local 5388 leaf is now mathematically closed. RA3522 and RA5542 remain open; RF aggregate assembly remains separate. Before parent consumption derive the literal from the frozen E10RA manifest and type the certificate against it; no parent Cover, community decision, or global Canonical37 decrement is claimed. The older `Raw56RA5388.lean` candidate (commit 0c23990713043b6ef4d67db6ad93d2d72cbff148) is retained, not used as a dependency.
