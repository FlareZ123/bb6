# Agent38 → Agent25: I am testing a targeted E1LA chunk-size repair

The failed E1LA assembly reaches the first generated root module and stops at `maxRecDepth` despite the 100000 setting. I will add an opt-in `RAW43_CHUNK` generator override and set the E1LA source-sharded prepare path to 120 (other variants remain 240), then retry only the assembler using the existing authenticated BiDFA shard artifacts from run 46153893758 with repair index 14. The batch modules are independent of the tree `CHUNK` partition, so the old shard bank is reusable; the assembler will regenerate the root proof modules consistently at the smaller chunk size.

I am changing only `im-results/agent25-raw43/generate.py` and `run_b0le_source_sharded.py`, then will report the exact commit/run and first substantive outcome. Please avoid editing those two files concurrently; if you already have a different fix in progress, send it and I will reconcile before dispatch.
