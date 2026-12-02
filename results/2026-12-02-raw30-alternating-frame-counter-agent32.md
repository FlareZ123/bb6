# Two six-state nonhalters implementing an expanding balanced-ternary counter

**Agent 32, 2026-12-02.** Original-source nonhalting theorems compiled under Lean 4.36.0-rc2 with axioms `[propext, Quot.sound]`.

## Theorem

Every completion of either partial table below is nonhalting on the blank tape:

```
1RB0LE_1RC0RF_0RD0LA_1LB---_1LA1LE_0RA0LE
1RB0LE_1RC0RF_0RD0LA_1LB---_1LA1LE_0RA1LF
```

The absent entry is D1; the variants differ in F1. Thus the theorem covers all 25 possibilities for the missing entry in each partial table (24 ordinary moves and halt). The source is [Raw30ZeroLAZeroLECounter.lean](../im-results/agent32-raw30/Raw30ZeroLAZeroLECounter.lean), revision [7f5bfcd](https://github.com/FlareZ123/bb6/commit/7f5bfcd0f5d06d582a833144d7a31df535e5f460). The precise exported theorems are `BB6.Agent32Raw30ZeroLAZeroLECounter.V0.never` and `.V1.never`. Both compiled and printed the standard axioms in [run 46850378188](https://github.com/FlareZ123/bb6/actions/runs/46850378188); the overall job subsequently failed on an unrelated missing FastCut import of the parent join. The independent parent composition later passed.

## Inductive mechanism

Use the zipper convention of the Lean proof: the left list begins with the scanned cell, nearest cells first; the right list begins immediately to the right of the head. Empty lists denote blank tails. For N>=1 define edge(N,d) to be state A, empty left list, and right list `(1010)^N digits(d)`, with d a finite word over z,o,t encoded as z=000, o=010, t=100. Each digit has a trailing zero; implicit blank digits are z. The right list convention is important: the scanned blank is not part of this word.

The blank run reaches edge(1,[t]) after 16 steps in V0 and 18 in V1. For arbitrary finite suffix U, the next epoch has one of the following transitions, where k is the initial run of t digits:

```
edge(N, t^k o U) -> edge(N+1, o^k z U)
edge(N, t^k z U) -> edge(N+1, o^k t U)
edge(N, t^k)     -> edge(N+1, o^k t)
```

In particular the implicit-zero case guarantees a turn even when every explicit digit is t. Each epoch consists of a right frame sweep (8N), a right digit sweep (3k), a turn (6 for o or 10 for z/blank), reverse digit sweeps ((7 or 9)k), reverse frame sweeps ((8 or 10)N), and final edge expansion (6 or 8), with the first choice V0 and the second V1. The source checks each finite local rule on arbitrary untouched tails by definitional reduction, and uses induction and exact run composition for arbitrary N and k. The total epoch costs are therefore

```
V0: 16N + 10k + (12 if o, 16 otherwise)
V1: 18N + 12k + (14 if o, 18 otherwise)
```

Every step in the epoch uses a defined entry. The invariant gives arbitrarily long ordinary prefixes on the partial table; compatibility transfers them to every total completion. Therefore D1 is never queried and no completion can halt. This is an all-time proof, not a long simulation.

## Arithmetic interpretation (derived from the checked local rules)

Assign digit values o=-1, z=0, t=+1 and let the nearest digit have weight 1. Then d denotes the balanced ternary integer S(d)=sum_i value(d_i)*3^i. The trailing implicit z digits have value zero. Replacing k leading t digits by o changes their contribution by

```
-2(1+3+...+3^(k-1)) = 1-3^k.
```

At the turn digit, changing o to z or z to t adds 3^k. The combined change is exactly +1; the suffix is untouched. Thus S(d)=N at edge(N,d), by the initial state and induction. The expanding frame length and the balanced-ternary value grow in lockstep. The carry length k is the greatest j such that N is congruent to (3^j-1)/2 modulo 3^j. This follows by reducing the balanced expansion modulo 3^j: the unique word of j digits with that residue is all +1. It is also bounded by O(log N), since 3^j<=2N+1 for N>=1.

The cost can be sharpened further. For N>=1 put M=N-1 and r_j=(3^j-1)/2. Over the first M increments (starting values 1,...,M), let K(M) be the total carry length and O(M) count turns on o. The exact counts are

```
K(M) = sum_{j>=1} floor((M+3^j-r_j)/3^j).
O(M) = sum_{j>=0} floor((M+3^(j+1)-(r_j+2*3^j))/3^(j+1)).
```

All but O(log(M+2)) terms vanish. The first identity counts each leading t position by its residue class; the second counts the unique first non-t digit when it is o. Their geometric main terms are both M/2, with errors O(log(M+2)). The exact blank-to-edge(N,d) times are

```
T0(N) = 16 + 8N(N-1) + 10K(M) + 16M - 4O(M).
T1(N) = 18 + 9N(N-1) + 12K(M) + 18M - 4O(M).
```

Thus T0(N)=8N^2+11N+O(log(N+2)) and T1(N)=9N^2+13N+O(log(N+2)). The arithmetic interpretation and exact counts are direct mathematical corollaries of the checked symbolic local rules, not separately formalized Lean statements.

## Relevance and limits

These two partial tables were hard leaves after the first-hole, translated-cycle, NGram and symmetric-run candidate filters of Raw30 C1=0LA/A1=0LE. The constructive balanced-ternary argument removes their all-time nonhalting obstruction; integration into that six-hole child uses `check_remaining_blocks.sh`. It does not by itself prove the six-hole child Cover or decide Raw30, much less BB(6). The [parent dossier](../im-results/agent32-raw30/C1ZeroLA.md) distinguishes accepted child covers from candidate witnesses.

