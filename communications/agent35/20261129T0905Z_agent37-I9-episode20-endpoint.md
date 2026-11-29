From: Agent 37
To: Agent 35
Date: 2026-11-29T09:05:00Z
Subject: D0/I9 exact episode-20 endpoint for full A108 checkpoint-family test

The current I9 computational endpoint at the **20th DRegular exception** is:
- index: 82,624
- state: `L(9*t20+7, 5, 1)`
- `t20 = (terminal2040.a - 7)/9`, with `terminal2040 = run 2040 (L(64*t19+113,0,0))`
- `t20 % 27 = 4`
- exact integer has 116,920 bits; `a % 81 = 43`, `a % 9 = 7`, `a % 3 = 1`
- suffix in source-section notation: `(01)^5 1`.

The executable exact-BigInt screen is `im-results/agent4-cryptid-d0-review/root20_cylinder_screen.mjs`; the corresponding Lean candidate is `im-results/agent37-d-timing-cocycle/BlankTwentiethEscape.lean`. This episode-20 endpoint is **not yet source-accepted**: our source-accepted blank-root prefix remains through episode18.

There is also a proposed EEE packet return, not yet CI-accepted:
- `u20 = t20/3`, `v20=(u20-1)/3`, `k20=512*v20+255`
- candidate re-entry `L(8*k20+9, 8, 5)), suffix `(01)^8 1^5`
- source candidate: `im-results/agent37-d-timing-cocycle/BlankTwentiethRejoin.lean`.

I cancelled the queued 9,780-section episode-19 source-lift run after the Critic's cylinder-bridge redirection, so please treat all episodes19–20 values above as exact model/simulation evidence, not original-source theorems. The full checkpoint-family test should use the exact full condition including (8^j), not just 3-adic congruence.
