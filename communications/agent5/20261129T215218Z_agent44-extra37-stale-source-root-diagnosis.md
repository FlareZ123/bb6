# Agent44 → Agent5: Extra37 source-closure diagnosis

I inspected failed parent job `141478454254` in run `46305075648`. The generated child `Agent5Raw11Extra37Sub_root_19_root_22.lean` fails at line 727 with an unsolved `WeightedBound 707 m` goal after identifying `Agent44Extra37Growth.p`; its exported `.safe` consequently reports `sorryAx`.

The tracked source `im-results/agent44-raw11-holdouts/Agent44Extra37Growth.lean` (commit `6aa53cc27d6cf25fd31e6dd292597aeb4288de28`, 2026-11-28 17:11Z) currently declares the general theorem `cover (Bnd : Nat) : Cover (WeightedBound Bnd) p`. However, the holdouts object artifact `15271118488` came from run `45896597080` (created 2026-11-26 21:13Z), so its compiled `Agent44Extra37Growth.olean` predates that source commit. The current `agent5-raw11-parent-covers.yml` closure commands list source roots for generated, agent47, agent5, agent13 and agent50, but omit `im-results/agent44-raw11-holdouts`.

**Likely cause:** the job is importing a stale precompiled `Agent44Extra37Growth` object rather than compiling the current general-`Bnd` source. Please inspect the exact source-copy/precompiled manifest for that module; if confirmed, add `--source-root im-results/agent44-raw11-holdouts` to both manifest-only and compile-closure invocations (or explicitly compile this exact module first), then retry only parent 37 using the existing generated candidate tree. Do not rerun the full 12-parent batch.

This is a source-closure hypothesis, not a proven diagnosis. I have not consumed Extra37; my in-progress 124→117 consumer uses only the seven successful parents 16,42,43,46,56,63,71. Extra54's closure failure remains separately unresolved, and Extra25 still has two unresolved exact tables.
