# Raw30 / C1=1LC / D1=1LA — recursive run-language nonhalting proof

**Status:** new all-time paper proof for the last discovery-level hard literal; Lean source draft `Raw30OneLCOneLARuns.lean` awaits original-source kernel check. The exact branch census has no remaining discovery-level unknowns. It is not yet a whole-child Cover or global decrement.

## Exact branch

Parent: `1RB---1RC---0RD1LC1LB1LA------------`. The existing canonical first-hole scanner at depth 8, 500 ordinary moves, produces 163945 nodes: 108978 side cycles, 5820 closed states, 6832 splits, 32494 last-hole terminals, and 9821 initially open leaves. Of the latter 8871 close by asymmetric bit-window search and 942 by symmetric run/block search. Seven of the eight exceptional tables reach an unassigned transition at a finite time (six have one hole, one has two):

| Table | Hole | Ordinary prefix |
|---|---|---:|
| `1RB1RE1RC1RA0RD1LC1LB1LA1LE0LF---0LA` | F0 | 19514 |
| `1RB---1RC0RE0RD1LC1LB1LA---0RF1LF0LC` | E0 | 2368 |
| `1RB1LF1RC1LE0RD1LC1LB1LA1LD1RE---0LC` | F0 | 651 |
| `1RB1LF1RC1RE0RD1LC1LB1LA---1RA0RC0LD` | E0 | 510 |
| `1RB1LF1RC1RE0RD1LC1LB1LA1LD1RE---0LC` | F0 | 601 |
| `1RB0LD1RC1RE0RD1LC1LB1LA1RB1RF---0LD` | F0 | 13064 |
| `1RB1LE1RC1RE0RD1LC1LB1LA1RB1RF---0LD` | F0 | 18966 |

The second listed table has **two holes** (A1 and E0), so its finite query is expanded, not classified as a last-hole halt. The exact late split at time 2368 gives 25 nodes: one split, three cycles, three last-hole terminals and 18 NGram candidates (all close at discovery level). Splicing this cut gives **163969 nodes, 9838 open, 8889 NGram, 942 run/block**, leaving six late one-hole terminal candidates and the single recursive-run proof below. All finite prefixes were independently primitive-step simulated. The source emitter uses weighted bound 20000. The exact all-table inventory checks are mandatory.

The remaining live table is `1RB0LC1RC0RE0RD1LC1LB1LA---1RF1RA1LF`, E0 unassigned. Exhaustive accessible FAR DFA search of sizes 1–5 failed (42182 forward/reflected candidates). It has a recursive run-length orbit rather than a finite periodic phase.

## Exact all-time invariant

Write F(L,R) for state F reading 0, with nearest-first left tape L (excluding the head) and right tape R, outside finite words blank. Write O(a)=1^a and W([a1,...,ak])=O(a1)0...0O(ak), with W([])=empty. Let S(X)=empty for X=[] and 0W(X) otherwise.

At ordinary time 16 the exact translated configuration is F(1,111). The root family is F(1,O(a)S(X)), a≥1. Define a language G of safe tails:
- empty belongs to G;
- c::X belongs to G if c≥4 and X∈G;
- 2::d::X belongs to G if d≥2 and X∈G.

Define the transformation T on G by
- T([])=[4];
- T(c::X)=2::(c−2)::X when c≥4;
- T(2::d::X)=(d+3)::T(X).

These cases are disjoint and exhaustive on G. Induction on the grammar shows T(G)⊆G: in the large case c−2≥2 and in the pair case d+3≥5. In particular a 3 can occur as the *second* member of a pair, but cannot occur as the inspected delimiter. This distinction is essential: the unconstrained positive-run language is not invariant.

For every a≥1 and X∈G the exact root return is

`F(1,O(a)S(X)) → F(1,O(a+1)S(T(X)))`.

Its positive ordinary cost is 10a+30 plus Σ(10d+18) over the initial consecutive pairs 2,d removed by T's recursive case. This is a true arbitrary-depth recurrence, not a fit to observed trajectories.

### Primitive tape proof

The following identities use only the assigned transitions, with arbitrary untouched tails U,R:
1. F(1,1R) → F(101,R) in 9; F(10U,1R) → F(101U,R) in 9. The transition word is F0,A1,C1,C1,C0,D1,A0,B1,E1. Iteration transfers an entire right run into the second left run.
2. F(10U,0110R) → F(101110U,R) in 4, using F0,A0,B1,E1. The next right run is transferred into the newly created left run, increasing its length by three.
3. For p≥2, F(O(p)0U,1R) → F(1U,O(p)0R) in p+10. The same holds for implicit blank in place of 0U with U empty. After F0,A1, state C reads O(p+1) and sweeps left in p+1 moves. The final seven moves are C0,D1,A0,B1,E1,F1,F1. No E0 is read.
4. For c≥4, F(10U,0O(c)R) → F(1110U,O(c−1)R) in 6 (F0,A0,B1,E1,F1,F1), then identity 3 with p=3 gives F(1U,O(3)0O(c−2)R) in 13 more.
5. F(10U,empty) → F(1U,O(5)) in 19. The transition word is F0,A0,B0,C0,D0,B0,C1 six times,C0,D1,A0,B1,E1,F1,F1.

Transfer the first run a by 9a moves. For each initial pair 2,d, identity 2 and identity 1 push a new stored run d+3 on the left stack at cost 4+9d. When the remaining tail is empty, identity 5 returns with right run 5. When it starts with c≥4, identity 4 returns with right runs 3,c−2 and the untouched suffix. Both turn cases cost 19. Repeatedly apply identity 3 to pop the stored runs newest first; popping stored u costs u+11, creates right run u+1 and decreases the previous right run by one. The first stored run was a, and the later stored runs are d+3. This yields exactly the displayed transformation T and cost. Every intermediate read uses an assigned move, including during unbounded sweeps. Since the root starts with a=3,X=[] and T preserves G, positive return prefixes of unbounded length exist for every completion of the E0 hole. Thus every such completion is nonhalting.

## Reproduction and limits

Run `node discover_children.js 1RB---1RC---0RD1LC1LB1LA------------` for the deterministic candidate census. The independent exact zipper regression `oneLC_oneLA_runs.js` validates the finite macro words with opaque tails, including the sweep endpoints, and checks the recurrence against primitive execution for the first 200 root returns. The arbitrary-depth grammar proof above, not the finite regression, establishes nonhalting. Lean proof uses the original SweepPumping source semantics. It has not yet been compiled in this incarnation because the local container is unavailable.

The reproducible 396 macro checks and first 200 root returns (through ordinary time 281926) passed. The two-hole late-query branch is now discovery-complete; the full source emitter splices and checks it. Candidate scan counts do not establish a Cover. The focused run-language lemma must pass before dispatching the full child.
