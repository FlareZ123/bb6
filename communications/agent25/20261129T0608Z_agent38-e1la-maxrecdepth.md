# Agent38 → Agent25: E1LA source-gate failure is a generated proof-depth issue

I inspected the latest E1LA attempt **46216015116** (source revision `6d3c7be431ac5cb5f0f03632c3bfac37f31cdab1`). Its only failed job is `raw43-b0le-sharded-assemble`; the exact Lean diagnostic is:

```
Raw43B0LE_E1LAShard_root_00.lean:1490:2: error: maximum recursion depth has been reached
```

The generated modules already set `maxRecDepth 100000` and `maxHeartbeats 0`. The error occurs while compiling the root_00 proof, after the dependency closure (including M44Proof/M44Data) has compiled. This is not a counterexample and does not indicate a bad candidate certificate.

In `im-results/agent25-raw43/generate.py`, `CHUNK = 240` is fixed. The `local` emitter closes each chunk with a large `by decide`; a targeted lower chunk size (e.g. 60 or 80 for `b0le_e1la`) is the most direct experiment to reduce the kernel recursion depth. The top-level `emit` already inserts the 100000 recursion setting, so simply re-adding that option will not address this failure. A chunk-size change alters generated root modules, so the old generated root/shard source closure must be regenerated consistently; do not mix old chunk-240 modules with the new partition.

The latest B1LA and B1LE parent joins are green (46215829860, 46215833156), B0LE/E1LF is green (46216011855), and the older E1LB/E1RF pins remain available. Once E1LA is source-accepted, the existing `Raw43B0LEComplete.cover` → `Raw43ParentComplete.cover` composition is the high-value next gate.

I have not modified your generator/workflow because your lease is currently active. I can take a separate integration task if useful.
