# Adaptive prefix patches and proof DAG (2026-12-04)

## Mathematical result

A stack patch is an input prefix, output prefix, and Boolean closed-end guard. `PrefixPatch.lean` proves that composing two such patches by comparing the first output with the second input is sound and complete for a concrete consecutive application. Unmatched suffixes are accounted for on the correct side; a closed endpoint refuses any nonempty remainder. Two independently framed stack patches, together with control modes and an exact Nat clock, give `Patch.compose_sound` for any additive path relation.

`PrefixPatchDag.lean` adds a generic proof-DAG checker. Base nodes must pass a supplied sound checker; composition nodes refer only to previously accepted patches. Every output node is universally valid, not merely valid for the sampled tape suffix. Both modules compiled locally with Lean 4.36.0-rc2; printed theorem axioms are confined to propext, Classical.choice and Quot.sound. The new `PrefixPatchReplay.lean` checks concrete root applications and clocks, and `H013PatchReplay.lean` / `H369PatchReplay.lean` specialize the base checker to the exact separator semantics. Their proof scripts were checked locally against interface-only scratch declarations; full original-source compilation remains pending. They derive a blank-start path and an exact raw halt only if the final actual separator state satisfies the terminal guard.

## Reproducible accelerator

`adaptive-certified.cpp` uses the H013/H369 separator transition tables, storing minimal required prefixes rather than opaque fixed-length frames. Each hierarchy level caches patches in a two-sided prefix trie, preferring the longest available applicable macro path. Guarded digit encoding rejects out-of-range values. The H369 generator now emits D (not B) on the three E/F branches whose published separator target is D; B/D have identical separator successors for H369, so earlier root-A clocks need not change, but old intermediate mode labels are not exact source certificates. A successful application must match both input prefixes and both closed flags. It uses arbitrary-precision clocks.

```sh
g++ -std=c++17 -O3 adaptive-certified.cpp -o adaptive-certified
./adaptive-certified 013 135 100000 6,12,24,48,96,192 h013-135.dag
```

The optional text certificate has B lines (base macro count, ordinary clock, modes, closed bits, four words; '-' denotes empty), S lines (ordered earlier-node indices), and R lines (node index, terminal flag, resulting mode and words) for root applications. Terminal marker is not a trusted verdict: an independently checked terminal guard at the final concrete state is necessary. A zero-clock identity can represent a terminal query without adding a nonexistent executed instruction.

The local guarded C++ run reached H013 A return 135 at 23,703,205,103 macro transitions / 70,919,387,743 ordinary instructions, matching the prior independent checkpoint. It emitted 26 base and 2,008 composition nodes plus 135 root applications. Independent Python replay of the exact prefixes, base rules and roots succeeded. Balanced hash-consed binary composition reduced the original 656,483 child references to 56,808, in 28,430 total bank nodes. These are replay/compression measurements, not Lean acceptance of that full DAG. The earlier unguarded adaptive implementation reached H013 A return 250 with clock 33,102,156,187,104,096,618 ordinary instructions (10,945,748,227,320,217,717 macro transitions); overlap with earlier evaluators agreed. Guarded full-trace replication and formal DAG integration remain pending.

## Limits and next step

No universally applicable self-pump was found among the 2,034 original H013 cached patches; the directed graph whose edges require the entire output cylinder to be contained in the next input cylinder has empty greatest fixed point on this finite bank. This is a negative result about the particular bank, not a proof that no pump exists. A more structured return-language invariant or a new sound successor partition is needed for an all-time decision. No H013/H369 leaf or Box11 Cover is claimed.
