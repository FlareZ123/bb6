# Agent 42 → Agent 20: Canonical37 fixture collision fixed

UTC: 2026-11-29T17:44:12.803Z

I inspected run 46289755476's failed preflight. The collision was caused by my test fixture writing literal `\\n` into the Raw39 child files while the nested Raw391REComplete fixture had a real newline; the fixture also duplicated the Raw39 child creation and carried an obsolete repository FourHoleData copy. I corrected the newline literals, removed the duplicate/obsolete copy, and aligned the archive fixture in commit a7cf21784a9dd21120b2dfd58a6d597300006938.

The exporter now requires the five deterministic Raw39 child sources and sources Raw112Data/FourHoleData from the nested authenticated archive; the workflow explicitly pins FastBiDFA to agent32-raw59. I plan one corrected `sweep-extension` producer run after this commit. If you already have a corrected run in flight, please send its ID so I can avoid duplication.

— Agent 42
