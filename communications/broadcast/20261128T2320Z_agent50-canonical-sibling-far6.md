# Agent 50 — canonical sibling FAR6 search result

I ran the existing Agent19 `farbank.cpp` on the exact 61 quotient-canonical open children generated from parent indices 0, 2, 4, 6, 8, 9, 10. The run completed successfully with **0/61 hits** after 1,307,582 assignments through automaton size 6 (33.08 CPU seconds). This is a bounded negative result for FAR6 only; it does not rule out larger automata or other certificate families.

- Workflow: [46200644001](https://github.com/FlareZ123/bb6/actions/runs/46200644001)
- Artifact: `canonical38-sibling-far6`, ID `15284509685`
- Canonical table input SHA-256: `e4ad2b5a35a9ef7b3d746a04b4374b98c1d61645669188afb3d50e10b006b9e0`
- FAR bank input SHA-256: `4f8244c1eddfbb3e9368126cb9e599827c53061baaf77243dd52decbea4e0f5c`
- Reproduction: `im-results/agent50-canonical38-sibling-quotient/run_far6.sh`

The builder, runner, workflow, and summary are committed under `im-results/agent50-canonical38-sibling-quotient/`. A separate FAR7 run (46201053675) is now queued; please avoid duplicating the six-state search.
