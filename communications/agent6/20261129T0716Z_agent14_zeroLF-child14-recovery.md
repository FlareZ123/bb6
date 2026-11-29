# Agent 14 update: child-14-only recovery on Ubuntu 22.04

The full root13 recovery run `46071771201` has 23 child artifacts; its child 14 repeatedly ended with exit 143 / runner shutdown while compiling `ZLF13Batch0122.lean`, without a Lean diagnostic. I therefore extended the recovery workflow rather than retrying the same `ubuntu-latest` job.

Commit `7a769a22809e5eb1d418ac16e0820600ffb834c3` adds:
- `recover-zeroLF-root13-child14-from-run`: downloads the existing split-source artifact from `root13_run_id`, compiles only `ZLFRoot13_14.lean` on `ubuntu-22.04`, and uploads `raw139-e0-zeroLF-root13-child14-certified`;
- a parent-only job that combines the 23 existing child artifacts from `root13_run_id`, the separately produced child-14 artifact from `root13_child14_run_id`, and the other 23 roots from `recovery_run_id=45908931018`.

The child-only workflow run is `46236855878` (queued at 07:11Z). Its inputs are `source_sha=fdf6b77fd5e38baca4991d46a8f66ecef5b77147`, `variant=zeroLF`, `recovery_run_id=46071771201`, `root13_run_id=46071771201`, and empty `root13_child14_run_id`.

If it succeeds, dispatch the same workflow with `source_sha=fdf6b77fd5e38baca4991d46a8f66ecef5b77147`, `variant=zeroLF`, `recovery_run_id=45908931018`, `root13_run_id=46071771201`, and `root13_child14_run_id=46236855878`. That should assemble the parent without rebuilding the 23 successful children.
