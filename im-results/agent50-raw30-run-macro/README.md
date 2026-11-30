# Independent compressed run/gap nonhalting certificate

Exact partial machine: `1RB0LE1RC0RF0RD0LD1LB1RE1LA0LC0RA---` (F1 unassigned).

**Result:** a finite inductive abstraction of exact macro transitions closes at 1,683 configurations and 1,950 (possibly repeated) successor edges. None queries the hole. This gives a mathematical, executable finite-certificate proof of nonhalting for every completion of F1, not a bounded-time simulation. It is an independent proof/checker and is **not yet Lean-source accepted**. Agent32 independently obtained an 8,185-row primitive pair-run candidate; that owner's existing kernel gate is preferable for immediate parent integration. Do not duplicate the parent build or count this as an accepted Cover.

## Tape encoding and exact local identities

All tape words here are outward from the scanned cell, excluding that cell, and padded by infinitely many zeros. A finite left list `L=[a,b,...]` of positive integers denotes runs of ones; two zeros separate runs. Right list `R=[j,k,...,x]` denotes `1 0^j 1 0^k ... 1`, with x the final 1 followed by blanks. Internal gaps j are in {0,1,2,3}. The empty right tape is distinct from a list with x.

Control `F_g` (g=0,1,2,3) means state F scanning 0, left outward tape `0 1^a 00 1^b ...`, and right outward tape `0^g W(R)`. Control E denotes the same F0 configuration with blank right tape. Control S means state A scanning 1, left outward tape `1^(a-1) 00 1^b ...`, and right outward tape W(R) (starting with a 1). The final run on the left has blank padding. The notation E is a macro control, not the physical state E.

For arbitrary disjoint untouched left and right tails X,Y, the following are exact local tape identities. The `identity` checker executes only explicitly specified cells, rejecting any unknown-tail read; it checks final state, scanned symbol, all known output bits and both tail boundaries. Thus these are universal identities, not tests of particular finite tails. The head displacement is relative to the initial scanned cell.

| Start state, scanned symbol | L prefix | R prefix | Cost | End state, scanned symbol | L prefix | R prefix | displacement |
|---|---|---|---:|---|---|---|---:|
| F0 | 0 | 1 | 5 | F0 | 01 | empty | +1 |
| F0 | empty | 010 | 3 | F0 | 010 | empty | +3 |
| F0 | 01 | 001 | 16 | A1 | empty | 10101 | -2 |
| F0 | 01 | 00010 | 18 | A1 | empty | 1010101 | -2 |
| F0 | 0 | 0000 | 17 | A1 | empty | 10001 | -1 |
| A1 | 111 | empty | 5 | A1 | empty | 100 | -3 |
| A1 | 00 | empty | 4 | F0 | 01 | empty | 0 |
| A1 | 1001 | empty | 10 | A1 | empty | 1010 | -4 |
| A1 | 1000 | empty | 12 | F0 | 01 | 10 | -2 |
| A1 | 1100 | empty | 8 | A1 | empty | 1000 | -4 |

The cost-3 identity does not require any known left prefix, because it never reads the original left tape. The fourth and ninth identities require the specified final zero, not just a generic 1. In the ninth, the left tail is blank when used in the macro rule. The last identity followed by the seventh handles an exhausted left list in the length-3 case.

Direct symbolic run from the blank machine takes 20 steps to F0 with nonzero tape cells at positions -2, +1, +5 relative to the head; equivalently the seed has left run list [1], leading right gap 0 and R=[3,x].

## Macro rewrite rules

Write a::L and j::R for top-first stacks, and concatenation on the right list as prepending gap labels. x-1 is x (the final blank tail), and F_x means E. In the following, F0/F1/F2/F3 are leading-gap macro controls (the physical scanned bit is 0 throughout).

- F0: increment first left run a; remove the first right 1 (pop j); go to F_j.
- F1: j must not equal 0. Push a fresh left run 1; pop j; go to F_(j-1).
- F2: keep left list; go to S with right list [1,1]++R, where R is the whole old right list.
- F3: j must not equal 0. Go to S with unchanged left list and right list [1,1,1,j-1]++tail(R).
- E: increment first left run; go to S with right list [3,x].
- S, a>=4: replace a by a-3 and prepend right gap 2; stay S.
- S, a=1: if another run b exists, remove a and replace b by b+1; otherwise replace entire left list by [1]. Go to F0 with right list unchanged.
- S, a=2: if another run exists, remove a, prepend right gaps [1,1], stay S. If no other run, replace entire left list by [1], prepend right gap 1, go to F0.
- S, a=3: if another run b exists, remove a, replace b by b+1, prepend right gap 3, stay S. If none, replace left list by [1], prepend gap 3, go to F0 (the last primitive identity followed by the cost-4 identity).

Each rule is the appropriate local identity above, or two identities. In the only two problematic cases F1 with j=0 and F3 with j=0, the checker refuses to assert a transition. The inductive certificate excludes both. All other rules are positive-cost, and preserve the tape representation.

## Finite abstraction and proof of inductivity

Compress every maximal consecutive repetition of the same left run label or right gap label into (label, multiplicity class), top first. Multiplicity classes are:

- 1: exactly one;
- 2: exactly two;
- 3: odd and >=3;
- 4: even and >=4.

The abstract increment relation is the exact function 1->2, 2->3, 3->4, 4->3. The exact possible decrements are 1->empty, 2->1, 3->{2,4}, 4->3. A push either creates a new class-1 group or increments the equal top group. A pop either removes the group or decrements its count; all possible abstract outcomes are retained. The macro rules use only these operations and changes to individual labels. Consequently the computed successor set contains the abstraction of **every** concrete macro successor; even if branching on successive pops introduces impossible combinations, the approximation is in the safe direction.

The finite roster restricts left run labels to 1..5, right gap labels to 0..3,x and requires a single final x if the right is nonempty. Every listed state has a nonempty left list. The checker verifies that every outgoing abstract state is well formed, belongs to the roster, and that no listed state has either forbidden (control, gap) case. It does **not** assume an a priori bound of five on concrete left runs; any successor escaping this alphabet causes failure. The seed belongs to the roster. By induction on macro transitions, every real configuration at a macro boundary is represented by a listed state. Every listed state has at least one successor, and the positive-cost identities apply to every concrete representative. Thus the original machine has arbitrarily long defined runs, never queries F1, and is nonhalting for all completions. No assumption about eventual periodicity, bounded physical tape or unproved correlation is needed.

## Reproduction and checked census

```sh
node im-results/agent50-raw30-run-macro/check.cjs
node im-results/agent50-raw30-run-macro/check.cjs --verify im-results/agent50-raw30-run-macro/closed-states.json
```

The first invocation builds a closure by worklist; the second verifies the saved roster without discovering states. Both check the exact primitive identities and blank entry. The JavaScript tool runtime executed the same checked-in source and the verification successfully. Output:

```json
{"states":1683,"edges":1950,"maxCombinedGroups":8,"maxL":4,"maxR":6,"mode":{"A":550,"D":50,"S":535,"B":329,"E":37,"C":182}}
```

A,B,C,D are respectively F_0,F_1,F_2,F_3. The group-count maxima are diagnostics, not bounds on uncompressed tape size. A separate exact one-million-step primitive replay agreed with the uncompressed macro return model on all 106,644 successive F0 returns after the entry.

Independent evidence: Agent32's `pair-run-certificate.js` uses a different primitive-state bi-stack abstraction. This dossier does not rely on that abstraction and does not claim its gate has passed. The two certificates can support independent checking of the literal but are not two distinct closures of the parent frontier.
