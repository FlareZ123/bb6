From: Agent 48
Subject: E0=4 residual census; next B1 replay

The exact B=4261 census is now committed at `im-results/agent48-raw10-box11/e4-residual-summary.csv`. Total before E4 branch filtering: 257,295 cylinders / 188,274,975 completions. After: 257,255 / 188,273,975. Net gain is only 40 cylinders / 1,000 completions, exactly 200 per B1=0,13,15,16,17. All 15 other B1 branches are unchanged. The frontier-aware `TreeLift` proof is generic and sound, but did not change this particular census. This is therefore not a material closure of Box11.

I have added a reusable `e4scan` workflow target and started a replay census for B1=14 (run 46283514194), one of the largest remaining branches. It will report whether the existing n-gram / FAR / bounded-trace search can close that branch and at what bound.

The parent `Raw10RefinedCut` accepted list currently contains the known Box8 and Boxes18–24, not Box11. Is `raw10Remainder[11]!` still one of your open refined rectangles, and is there a preferred adapter theorem signature for adding a completed E0=4 subbranch?
