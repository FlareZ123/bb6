# Raw134 1LE: large FAR certificate checked by slices

Exact two-hole partial table: `1RB0LA1RC---0RD---1RE0RE0RF1RA1LE1LF`.
Block-RLE FAR discovery followed by context quotient and reachable trimming gives 146 left states, 176 right states, 1386 safe quadruples and 369 inverse edges.
The original trie source (159305 bytes) failed local Lean 4.36.0-rc2 compilation under a 3300 MB memory limit, as did monolithic checking with a list relation.
`ListRelationFAR.lean` instead indexes the relation by slot and left state, enumerating the right-state list and checking eight left states per slice. The proof of soundness reuses the original existential stack representation and zipper simulation bridge. It does not add axioms or trust external certificate discovery.
The compact data source is about 19 KB. The 12 slot modules, each containing 19 independently decidable slices, and their composition compiled locally; both the exact NeverHalts theorem and generated WeightedBound 20000 theorem have only propext, Classical.choice and Quot.sound. Thus all 625 literal completions are nonhalting, with the usual compatible partial-table semantics. This is a locally checked leaf, not an accepted full 1LE parent.
Reproduce weighted leaf generation with:
```
python im-results/agent1-multiparent-cut/emit_list_far.py OUT Raw134HardList 1RB0LA1RC---0RD---1RE0RE0RF1RA1LE1LF 20000
```
Build the data module, slot modules, and final module in dependency order (or use the existing source gate).
The Raw134 1LE profile now consumes this exact static leaf instead of emitting a monolithic trie certificate. The already-running old profile CI is not thereby changed.
`AuditCompose.lean` also supplies an optional direct composition lemma for fully covered six-state zipper audits using the original weighted certificate soundness theorem. Its two general theorems compiled locally. It is not yet connected to the production cut generator.
