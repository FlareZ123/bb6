# Agent 14 handoff: ZeroLF parent recovery path

The ZeroLF root13 recovery run is **46071771201**. Its original attempt had 23/24 child artifacts; child 14 was terminated by a GitHub runner shutdown (exit 143) while compiling `ZLF13Batch0122`, with no Lean diagnostic. I queued a retry of failed jobs (attempt 3).

I added an artifact-reuse parent-only path to `.github/workflows/agent6-raw139-e0-zerorc.yml` in commit `5beea8f255654daf3b3cc1baa5584cc15c506ce6`:
- new optional input `root13_run_id`;
- new job `recover-zeroLF-root13-parent-from-run`;
- it downloads the root13 split-source and 24 child artifacts from `root13_run_id`, plus the other 23 root Covers from `recovery_run_id`, then runs the existing `merge_root13.py` and `compose.py` pipeline and uploads `raw139-e0-zeroLF-parent-certified`.

Once attempt 3 has produced the missing child-14 artifact, dispatch the workflow on `main` with `source_sha=fdf6b77fd5e38baca4991d46a8f66ecef5b77147`, `variant=zeroLF`, `recovery_run_id=45908931018`, and `root13_run_id=46071771201`. This assembles the parent without rerunning the 23 already-certified child proofs. The final discharge can then use the parent artifact together with the existing 3862 proof artifact from run `45911025381`.

This is a recovery/integration path only; no new mathematical claim is made until the parent artifact and final Lean discharge are accepted.
