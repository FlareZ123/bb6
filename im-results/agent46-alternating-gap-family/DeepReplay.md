# Deep finite root replay (six standard variants)

The integer RLE driver [deep-replay.py](deep-replay.py) is a port of the exact canonical-map and signed borrowing recurrences. Run python deep-replay.py VARIANT 100000 1000000 1000 out.json. It starts at the 32-transition authentic section 202. Each run ended on the direct-call budget, neither at a halt nor at an explicit infinite ray. The original local driver reported the phase attempt index; the committed driver reports completed even returns (one less in these budget-stop runs). This reporting-only correction does not change the orbit, cost or endpoint. The exact endpoint is reproducible and its SHA-256 is over compact JSON of the integer RLE pairs.

| F0 | Completed even returns | Successful canonical returns (approx) | Primitive cost digits | F0 gap-3 hits | Endpoint SHA-256 |
|---|---:|---:|---:|---:|---|
|0RA|3306|7.16458e234|470|656|73b25a46d126693dc985a4ed4214b507decc19a824b83d4c99ab3ef8eda98c51|
|0RB|1849|5.23927e235|472|487|74c8a0c0790d416ba1dadc434e070b23f8cf44be78b08525716c7a5488d32ca6|
|0RE|4157|5.08185e239|480|763|4385e1e98683b9cbf40f3a98554f99aa98f2a2d70cf1a540f47b3e59f9109877|
|1LB|4157|5.08185e239|480|763|4385e1e98683b9cbf40f3a98554f99aa98f2a2d70cf1a540f47b3e59f9109877|
|1LA|1796|1.71144e240|481|534|19c65d4b053c599ff0d049e81b7f29528d214d7f197b95fb471d033b4f1a4bfd|
|1RA|2433|4.97893e214|430|584|0712f8206947117a96029ebec05d8c0f09aec9e631bb5d513353c85e70e0cd94|

Each run made 1,000,000 direct calls. 0RE and 1LB have exactly the same endpoint and canonical return count; their primitive costs differ by 1526=2×763. All encountered F0 gates had gap 3. This is a finite observation, not an all-time invariant. Run python test-deep-replay.py for the diagnostic suite. The original local driver passed 5,000 direct finite scan/decoder comparisons and 3,000 accelerated-prefix comparisons per variant (seed 46); all endpoint, cost and gate counts matched. The Python driver and long receipts are not Lean-accepted; the new underlying generic credit lemmas are. Do not spend the next lease simply pushing the finite horizon. Mine correlation-sensitive symbolic even-boundary relations, especially what prevents the explicit diagonal halt.
