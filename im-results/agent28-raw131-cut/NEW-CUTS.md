# Further checked Raw131 cuts (2026-11-30, checkpoint 1)

Fourteen additional distinct five-hole cylinders have unconditional local Lean 4.36.0-rc2 bounds `WeightedBound 1000` for every compatible completion, with checked first-hole paths and assignedCount 7. Ten are previously discovered but unaccepted witnesses; four are newly discovered with FAR up to four states and a 60000-node cap. All bound and filter theorems depend only on propext, Classical.choice, Quot.sound; reachable theorems use propext and Quot.sound. This is a proof advance for Raw131, not a decision of F224 or BB(6). In the normalized family the fourteen distinct cylinders account for 136,718,750 completions (each has five holes); the earlier nine certificates remain separate.

## Reproduction

Use the exact existing search.cpp, emit.py, Raw131CompleteBase.lean and Raw131KnownFilter.lean in this directory. Original semantic source/olean artifact 15220979453, SHA256 834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2. Set LEAN_PATH to the unpacked artifact and output module directory. The manifest new-checked.tsv columns are FAR maximum, node cap, root index, literal, node count, generated Lean SHA256. Reproduce both parameter sets separately (same search enumerator, all root indices 0..3999), use emit.py with maxseg=200 and a sufficiently large generation node cutoff, and retain each literal's indicated parameter set. Generate in separate directories to avoid replacing certificates of the same root index from a different search. Then compile the listed modules and Raw131NewCuts.lean.

The exact aggregate theorem BB6.Agent28Raw131.newCuts_frontier was checked locally against the generated oleans and the original source dependency artifact; its hypothesis omits exactly those frontier entries for which the existing proved tableOK filter matches one of the fourteen literal tables. This may be composed with nine_frontier. No revised exact parent frontier length or global representative decrement has been kernel-checked.

The wider search produced 140 candidate complete cuts total; candidates not in the checked manifests are not accepted proofs.

## 01:34 UTC checkpoint

The aggregate now has 40 additional kernel-checked five-hole cylinders (23 earlier FAR3 candidates and 17 FAR4 discoveries), all at weighted bound 1000: 390,625,000 normalized completions. The manifest and aggregate theorem are updated together. The exact original parent-frontier count remains to be checked; no global Canonical37 decrement is claimed.
