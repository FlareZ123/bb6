# Raw11 Extra29: source-accepted complete parent Cover; exact consumer pending

**Exact Raw11 extra-roster index 29 parent:**  
`1RB0LB_1RC1LC_0LA0RD_------_------_------` (table code `26318896915106664`).

**Established result:** the original-source Lean theorem `BB6.Agent5Raw11Extra29.cover` gives a complete `Cover (WeightedBound 886)` for this six-hole partial machine. Its six undefined transitions have 25 possible instructions each, so the theorem covers all `25^6 = 244,140,625` compatible completions.

**Source acceptance:** GitHub Actions [run 46231504879](https://github.com/FlareZ123/bb6/actions/runs/46231504879) completed successfully on Lean 4.36.0-rc2. The exact generated source closure compiled and its artifact upload succeeded. Artifact **15298053978**, `raw11-extra-parent-29`, is 129,403,459 bytes with SHA-256 `5708bf2cd417943df803cfcc1c2d335d23b832f0c092a25b0e19091b1807d0f3`. The prior pinned local compile reports only `[propext, Classical.choice, Quot.sound]`; the independent CI workflow rejects `sorryAx` and `native_decide`.

**Consumer status:** the exact Raw11 148→147 consumer is not yet accepted. Existing workflow run **46232449842** is queued with the accepted 299→148 predecessor (46164340074), Extra132 (46163290235), Extra140 (46157091467), and this Extra29 parent (46231504879). Until that consumer passes its original-source and axiom gates, the accepted Raw11 residual count remains 148.

## Candidate construction and reproducibility

The six-hole discovery run **45896597080** had already classified the five exceptional last-hole leaves of Extra29, as well as Extra24 and Extra30. The reconstruction in `scan.cjs` reproduces a retained candidate with 186,373 nodes, weighted bound 886, 137,896 side-cycle leaves, 2,411 bank automata, 1,882 FAR leaves, 7,767 splits and 36,417 last-hole checks. These are discovery/candidate statistics, not proof evidence.

Reproduce the candidate reconstruction from the repository root:

```sh
node im-results/agent44-raw11-extra29/scan.cjs /tmp/extra29-scan
RAW11_PARENT_KIND=extra node im-results/agent5-weighted-tnf-queue/generate-coarse-parent-shards.cjs 29 /tmp/extra29-scan /tmp/extra29-source 400 800
```

The first source-closure attempt, run **46176117900**, was cancelled after compiling 118/149 modules. Artifact **15277377720** retained all 149 source copies and the 118 compiled objects. The successful run 46231504879 resumed that exact checkpoint with `generation_run=46176117900`, `resume_checkpoint=true`, `parents=[29]`, and `generator=generic`; it compiled the remaining closure without repeating discovery. The workflow's source-copy-checked resume path is in `.github/workflows/agent5-raw11-parent-covers.yml`.

## Exact Raw11 consumer

The maintained source is `Raw11Extra29After148.lean`. It:
- proves the literal table code is `26318896915106664`;
- proves exact equality with the generated source parent;
- proves membership in the accepted 148-entry predecessor by `sameTable);
- kernel-computes the exact census `(prior.length, remaining.length) = (148,147)`;
- lifts the parent Cover at 886 to every common bound `B ≥ 4663);
- exposes `BB6.Agent44Raw11Extra29After148.raw11_cover_from_147`, conditional on Covers of all 147 remaining parents.

Run **46232449842** is the independent consumer check. Do not claim a 148→147 decrement until it succeeds. This branch is separate from the q0-151 148→147 candidate; combining both would require a new chained consumer, not arithmetic on two independent 148-entry predecessors.

## Scope

This is a complete local six-hole parent Cover, not a complete Raw11 Cover and not a BB(6) upper bound. Even after the consumer succeeds, 147 Raw11 residual Covers remain, and the global Canonical38 interface remains unchanged.
