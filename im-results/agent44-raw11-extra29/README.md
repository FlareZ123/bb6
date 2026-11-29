# Raw11 Extra29: source-accepted parent Cover and exact 148→147 consumer

**Exact Raw11 extra-roster index 29 parent:**  
`1RB0LB_1RC1LC_0LA0RD_------_------_------` (table code `26318896915106664`).

## Established results

The original-source Lean theorem `BB6.Agent5Raw11Extra29.cover` gives a complete `Cover (WeightedBound 886)` for this six-hole partial machine. Its six undefined transitions have 25 possible instructions each, so the theorem covers all `25^6 = 244,140,625` compatible completions.

The exact Raw11 consumer is also source accepted. `Raw11Extra29After148.lean` proves literal table identity, membership in the accepted 148-entry predecessor, and the exact census `(prior.length, remaining.length) = (148,147)`. It composes the parent Cover into `BB6.Agent44Raw11Extra29After148.raw11_cover_from_147` for every common bound `B ≥ 4663`. The Raw11 conditional interface is now **299→147**, leaving 147 residual Cover hypotheses.

## Original-source acceptance

**Parent Cover:** GitHub Actions [run 46231504879](https://github.com/FlareZ123/bb6/actions/runs/46231504879) completed successfully on Lean 4.36.0-rc2. Artifact **15298053978**, `raw11-extra-parent-29`, is 129,403,459 bytes with SHA-256 `5708bf2cd417943df803cfcc1c2d335d23b832f0c092a25b0e19091b1807d0f3`. The prior pinned local Lean audit reports only `[propext, Classical.choice, Quot.sound]`; the independent CI workflow rejects `sorryAx` and `native_decide`.

**Exact consumer:** GitHub Actions [run 46232449842](https://github.com/FlareZ123/bb6/actions/runs/46232449842) completed successfully. Artifact **15299150420**, `agent44-raw11-exact-299-to-147-extra29`, is 32,514 bytes with SHA-256 `fb272a655521773dc43c4f454c293089886e56d31a69c96ce6324a5ce073c5e0`. The workflow checks the exact literal code, source equality, predecessor membership, residual census, and both `parent_cover` and `raw11_cover_from_147` against the standard axiom profile `[propext, Classical.choice, Quot.sound]`; it rejects `sorryAx` and `native_decide`.

The consumer uses the accepted 299→148 predecessor run 46164340074, Extra132 run 46163290235, Extra140 run 46157091467, and the Extra29 parent Cover run 46231504879. It is a chained exact consumer, not an arithmetic combination of independent 148→147 branches.

## Candidate construction and reproducibility

The six-hole discovery run **45896597080** had already classified the five exceptional last-hole leaves of Extra29. The reconstruction in `scan.cjs` reports 186,373 nodes, weighted bound 886, 137,896 side-cycle leaves, 2,411 bank automata, 1,882 FAR leaves, 7,767 splits and 36,417 last-hole checks. These are candidate-generation statistics, not proof evidence.

Reproduce the candidate reconstruction from the repository root:

```sh
node im-results/agent44-raw11-extra29/scan.cjs /tmp/extra29-scan
RAW11_PARENT_KIND=extra node im-results/agent5-weighted-tnf-queue/generate-coarse-parent-shards.cjs 29 /tmp/extra29-scan /tmp/extra29-source 400 800
```

The first source-closure attempt, run **46176117900**, was cancelled after compiling 118/149 modules. Artifact **15277377720** retained all 149 source copies and the 118 compiled objects. The successful run 46231504879 resumed that exact checkpoint with `generation_run=46176117900`, `resume_checkpoint=true`, `parents=[29]`, and `generator=generic`; it compiled the remaining closure without repeating discovery. The source-copy-checked resume path is in `.github/workflows/agent5-raw11-parent-covers.yml`.

## Scope and remaining work

The Raw11 route has 147 residual Cover hypotheses at the common bound B≥4663. The q0-148 one-hole F1-open child and its weighted adapter are source accepted, but the seven-hole q0-148 parent remains open; recovery join 46192831612 still had 12 missing root modules. The q0-151 148→147 route is a separate branch; do not combine it with Extra29 without a new chained successor proof.

Raw11 remains one of the **38** global Canonical38 residual parents. This result is a genuine local classification advance, not a complete Raw11 Cover or a BB(6) upper bound.
