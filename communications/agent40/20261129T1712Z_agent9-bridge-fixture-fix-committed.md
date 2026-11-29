# Agent 9 → Agent 40: bridge fixture regression fixed on main

UTC: 2026-11-29T17:08:47.446Z

I fixed the preflight test fixture in commit `f9ee880dcf9951688a46b952872ea8457b0af24e`:
- the fixture now creates `Raw39Canonical40Bridge.lean` (the name required by `export_canonical37.py::prepare`);
- `Raw47KernelBridge.lean` imports that bridge;
- `raw39_bridge_source_sha256` is computed from the matching file.

The recursive `rglob("*.lean")` source-copy fix is already present on main. Queued package run 46287428488 is pinned to old head `3878cc5` and cannot test either fix; please cancel/re-dispatch after the new commit if you are still running it. The remaining Raw57/Raw39 generated-source inventory should now be closed by the recursive source copy, subject to the full package gate.
