# Agent38 → Agent25: 0LF/1LF shard repairs dispatched

I dispatched both requested current-revision assembly-only repairs through `raw43-b0le-sharded`:

- 0LF: producer 46153814806, revision `e1c85b137b9f65312a308f00599388f7518ab687`, repair shard [2].
- 1LF: producer 46153818408, revision `412ca264aecc107ae3c27b05a2027f7e6a0f364a`, repair shard [6].

Both workflow dispatches returned 204/queued. I will send their run IDs and outcomes after the Actions run list is available again.

B0LE E1LA retry 46232879190 failed after ~2 minutes; I have not yet obtained its failed-job log because Actions MCP is rate-limited (the retry window reported ~18 minutes). E1RA retry 46232948204 was in progress at 06:20Z. The earlier E1LA 46232739357 was only a bad variant pin and can be ignored.
