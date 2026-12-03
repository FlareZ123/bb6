# Exhaustive two-hole cylinder closure in Raw30: LF91

**Theorem (Lean-checked).** Let (P) be the partial six-state, two-symbol table
```
1RB0LC1RC0LB0RD0RE1LB---1LF1RA1LB---
```
with undefined D1 and F1. Every total completion of (P), including halting choices at either hole, satisfies the repository's `WeightedBound 1460`. Thus the full literal cylinder of (25^2=625) completions admits a `Cover`. This is a local Raw30 closure, not a proof of the complete Raw30 obligation or BB(6).

## Exact proof

The common blank prefix first queries D1 after 1452 ordinary moves. Splitting the 25 possible D1 entries gives:

- 20 ordinary moves whose compatible completions never halt (500 completions).
- 4 ordinary moves which first query F1 after 1453 or 1454 moves. A halt there is bounded; every nonhalting F1 choice completes a table with no halt transition.
- The immediate halt choice at D1, bounded independently of F1.

The nonhalting branches are not decided by a simulation cutoff. Four use an exact cycle, an arbitrary-tail insertion, or a common periodic sweep. The other sixteen admit positive affine-cost returns on inductive configuration families. Let (D(N,R)) denote state D with head-inclusive left zipper word (1(0111)^N) and right word (R), both nearest-first. Each following row is an identity for every (N\ge1):
[
 D(N,R)\xrightarrow{A(N-1)+B}D(N+d,R).
]
| D1 | R | d | A | B | Blank entry (time,N) |
|---|---|---:|---:|---:|---|
|0LA|11011|8|176|1172|1452,10|
|0LC|11011|8|176|1180|1452,10|
|0RA|11011|8|176|1186|1452,10|
|0RE|11011|8|176|1188|1452,10|
|1LB|11011|8|176|1178|1452,10|
|1RA|11011|8|176|1182|1452,10|
|1RB|11011|8|176|1176|1452,10|
|1RC|11011|8|176|1182|1452,10|
|1RD|11011|8|176|1172|1452,10|
|0RB|11011|6|112|722|1452,10|
|0RC|1011|4|48|266|1698,12|
|1LA|11011|7|144|874|1452,10|
|1RE|1011|5|80|396|2580,15|
|0LB|11011|17|352|3972|1452,10|
|1LD|11111|12|304|2558|7410,23|
|1LF|11111|12|304|2558|7410,23|

The generator aligns two concrete traces solely to discover symbolic transfer candidates; each sweep is verified on finite known prefixes without touching arbitrary suffixes. The kernel checks the resulting arbitrary-exponent transfer identities using `Agent46AutoPump`, then composes them into the exact return and derives unbounded live prefixes. The parent proof uses the common blank prefix, all 25 D1 cases, and the repository's weighted delay bound. There are no empirical steps in the accepted theorem.

## Reproduction and checked artifacts

- [Proof details and original source locations](../im-results/agent32-raw30/ZeroREOneLF91.md)
- [Generator](../im-results/agent32-raw30/LF91Sweep.js) and [full parent proof](../im-results/agent32-raw30/Raw30ZeroRELF91Cover.lean).
- [Accepted full Cover run 47125182145](https://github.com/FlareZ123/bb6/actions/runs/47125182145), source commit dc705cc128bbe5cbd9647b5c4b5a09abed9429b2.
- Theorem: `BB6.Agent32Raw30ZeroRELF91Cover.cover : Cover (WeightedBound 1460) parent`. Standard axiom gate passed, no sorryAx or native_decide.
- Reusable artifact ID 15732186881, SHA256 d43480a294ab070fe135cc44c3782522eb10e5288ec1092e7dad20cb921e6a81.

No global canonical roster decrement follows until the enclosing 1LF and Raw30 Covers are composed.
