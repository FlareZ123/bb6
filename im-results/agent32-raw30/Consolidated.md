# Consolidating the two independent Raw30 refinements

The earlier improved4 theorem has 2028 exact five-hole residual
cylinders, with multiplicity-weighted mass 36,933,593,750. The seven
source-accepted 0LB/B1 Covers subsume exactly 52 of these. Literal
ancestor inclusion is sufficient: if every assigned transition of p
is assigned identically in q, every completion of q is a completion
of p. No rerunning the earlier decision trees is required for this
logical implication.

| Accepted child | Removed old cylinders | Removed literal mass |
|---|---:|---:|
| 0LA | 6 | 97,656,250 |
| 1LC | 4 | 78,125,000 |
| 0LD | 5 | 87,890,625 |
| 1LD | 8 | 117,187,500 |
| 1RD | 6 | 97,656,250 |
| 0RE | 10 | 195,312,500 |
| 1RE | 13 | 253,906,250 |
| Total | 52 | 927,734,375 |

Thus the consolidated candidate frontier has 1976 cylinders and
mass 36,005,859,375 (23.5968% of Raw30).
The seven Covers and earlier refinement are independent accepted
results; the new consolidated theorem and diagnostics have not yet
been kernel-checked. [Raw30FrontierPrune.lean](Raw30FrontierPrune.lean)
provides the generic compatibility and monotone bound argument;
[Raw30Consolidated.lean](Raw30Consolidated.lean) applies it to the
improved4 version of Raw30.lean, not the original 2079-entry module.

Reproduce the computational census using
`python prune_frontier.py root3.tsv closures4.manifest` with the
original preorder and exact 51-table manifest from the improved4
reproduction. This checks all 51 matches and the original counts,
then applies literal ancestor inclusion, preserving multiplicities.
Independent exact JS enumeration also recovered these counts.
A subsequent complete Cover for 1LB/0RD would remove four additional
old cylinders of total mass 78,125,000 (candidate only).

The focused production Pump846 theorem is now kernel accepted:
[run 46266480391](https://github.com/FlareZ123/bb6/actions/runs/46266480391),
artifact 15313362065, SHA256
4706b0cbc181a57552aeda2169c4d8d96ca3aae4a154c649cec52661f9c15afd.
Its nonhalting theorem depends on [propext, Quot.sound]. This does
not constitute the complete ZeroLE Cover.

No global roster decrement or BB(6) upper bound follows from the
consolidation alone.

The generic ancestor-pruning module is scheduled for source acceptance against all seven immutable accepted root artifacts in [run 46270003058](https://github.com/FlareZ123/bb6/actions/runs/46270003058). For the exact consolidated module, reproduce the improved4 build as in [Next.md](Next.md), then compile `Raw30FrontierPrune.lean` and `Raw30Consolidated.lean` with `LEAN_PATH` containing `improved4/` and its entire dependency closure plus the seven accepted artifact module directories. Run `prune_frontier.py` independently before the Lean diagnostic evaluation. Do not substitute an older `Raw30.olean` with the same module name.

At 14:03:40 UTC, generic ancestor-pruning source check 46270003058 succeeded: isExtension_sound [propext,Quot.sound], refine_accepted [propext,Classical.choice,Quot.sound]. Artifact 15313019274 SHA256 f9f741cc9c7c685bc67919d50139f6392d73d2496f333161c9f25a5b9da7cc56. Exact consolidated count module still needs improved4 dependencies; no unconditional Raw30 Cover.
