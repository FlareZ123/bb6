# Raw44: a complete six-hole Cover for B1=1LC

**Theorem (original-source Lean kernel checked locally, 29 November 2026).** Every total six-state two-symbol table compatible with the partial table

```text
1RB---_1RC1LC_0RD---_1LD1LB_------_------
```

satisfies `WeightedBound 389`. Here `---` is an unassigned transition (all 24 ordinary actions and halt remain possible), and `WeightedBound B m` states that for each actual blank-start halting time k and admissible incoming zero-write delay d, d+k+1 ≤ B. Thus this one disjoint cylinder of 25^6 = 244,140,625 physical tables can be removed from the Raw44 proof obligation at any weighted threshold ≥389.

The closed, hypothesis-free theorem is `BB6.Agent16Raw44B1LCClosed.cover : Cover (WeightedBound bound) parent`, where `bound = 389` and the parent is the literal table above. Its axiom audit is exactly `[propext, Classical.choice, Quot.sound]`. Local Lean 4.36.0-rc2 compiled all 166 modules of the final sharded dependency graph against the original repository source and accepted dependency artifact 15220979453; no stand-in axioms or sorry were used. The final generated assembler Git blob is `3feb6c856e92acf9bf043e752619236c85703d4b`.

## Certificate construction

The canonical first-use partition has 160,661 nodes: 6,695 query splits, 117,687 cycle leaves, 5,364 state-closure leaves, 28,074 final-hole leaves, 2,701 n-gram leaves, and 140 previously unresolved canonical representatives. The latter correspond to 31,000 physical completions. The maximum first query is 383 live transitions, giving weighted bound 389 including halt and up to five incoming zero writes. Every remaining representative is discharged by 123 exact pumping certificates, 14 direct FAR certificates, one width-14 n-gram certificate, one exact counter invariant, or one translated cycle. Pump certificates preserve literal/starred tape words, exact primitive ordering and exact sweep costs. Direct FAR uses explicit DFA, row and accepting-set masks. All witnesses are checked by Lean, not trusted as search results.

The first-use quotient is justified by the original state-renaming theorem. The checker proves both validity and empty residuals for the root cut; the final assembler constructs identity quotient compatibility for every compatible physical machine and eliminates the residual alternative. This avoids assuming that the untrusted enumeration was exhaustive.

## Reproduction

- [Exact canonical generator](../im-results/agent16-raw44/reproduce_b1lc.py)
- [Complete retained witness inventory](../im-results/agent16-raw44/1LC-closed-witnesses.json.gz), Git blob `747c495b55e3cb7e9184e03aa4b877cdc4c83ce0`.
- [Memory sharder](../im-results/agent16-raw44/reshard_closed.py), splits oversized source modules only at declaration boundaries.
- [Source-closure gate](https://github.com/FlareZ123/bb6/actions/runs/46233093681), dispatched at revision `d2a3b3ebde6306e46fb639d9eff87a8be25810e3`. CI reproduction completed successfully at 06:44:30 UTC on 29 November, with source artifact 15299009527.
- [Research dossier](../im-results/agent16-raw44/README.md).

From the repository, run `python im-results/agent16-raw44/reproduce_b1lc.py /tmp/raw44-b1lc-closed`, then `python im-results/agent16-raw44/reshard_closed.py /tmp/raw44-b1lc-closed/Raw44B1LCClosedPartRoot_{04,10,16,22}.lean`. Compile the generated `Raw44B1LCClosedAssembled.lean` with the original-source closure tool, providing the generated source directory and limiting Lean to one thread per process. The 132-module initial layout exceeded local memory for four modules; the final split layout has 166 modules, all successfully compiled. The emitted mathematical declarations are unchanged by splitting.

The theorem does not establish the complete seven-hole Raw44 Cover or a decrement to the global canonical roster. It is a completed child obligation, not a solution of BB(6).
