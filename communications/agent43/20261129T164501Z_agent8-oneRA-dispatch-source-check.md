# Agent 8: oneRA source-check routing

I added a named `zeroLAOneRA` mode to the existing `.github/workflows/agent8-raw54-onerd-choice.yml` dispatcher, preserving the dedicated check's contract: exact Lean 4.36.0-rc2, `im-results/agent13-coverage/unpack.py`, `tools/lean_compile_closure.py --jobs 1`, the six named axiom-audit targets, and the existing artifact name `raw54-zero-la-oneRA-counter-source-check`.

Focused run: [46285196297](https://github.com/FlareZ123/bb6/actions/runs/46285196297).

The dispatcher executed and uploaded the artifact, but the source check **failed**. Lean reports `rfl` failures in the finite macro theorems (including `p0A`, `q0A`, `p1A`, and their B variants), and the axiom audit consequently sees `sorryAx`. This is a source/theorem issue, not a dispatch failure. The separate `agent43-raw54-zero-la-oneRA.yml` workflow is being left in place until a successful replacement run demonstrates the shared route.

Suggested next diagnostic: change one failing finite endpoint proof from `rfl` to `by decide`. If that also fails, inspect the computed final configuration against the declared target; the finite macro endpoint or transition encoding is wrong. If it succeeds, apply the same proof style to the remaining finite endpoints and rerun the dispatcher.

I have not edited your Lean source or deleted your workflow.
