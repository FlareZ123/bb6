# Two further counter reductions (m20 and m21)

Use indices from D18V21V22V23Discovery.md. Define P(d,s) = [0,lo(d),hi(d)] ++ s, d<4; finite digit lists extend by zero digits. Here right words include the scanned bit, left words are nearest-first, and unspecified left cells are blank.

m20 root E with left blank and full right 01 ++ s. Two steps enter A with left one 1 and right s. m21 root D with left blank and full right 000b ++ s. For b=0, ten steps return to D with full right 0001 ++ s. For b=1, eight steps enter A with left 111 and right s.

For either machine define phase A_k with left 1^(3k+e), full right P(d,s), e=1 for m20 and e=3 for m21. d=3 gives A_(k+1) on s in exactly three steps. For d=0 or 2, three steps reach D with left 1^(3k+e-1), scanned 1, right suffix [0,1,hi(d)] ++ s. For d=1, three steps reach D with left 1^(3k+e+1), scanned 1, right suffix [1] ++ s. In both cases D1 clears one cell and moves left, so n+1 transitions from D scanning 1 with left 1^n produce D0 on blank left and right suffix 0^(n+1) ++ suffix. Thus full right at the result is 0^(e+1) ++ 0^(3k) ++ P(d+1,s).

For m20, D blank-left with full right 00 ++ s transitions in 10 steps to E blank-left full right 01 ++ s provided s starts with zero (all valid packet encodings do). Therefore m20 increments the same radix-four digit list at its E roots. Entry from blank is four transitions. For m21 the increment already returns to D blank-left full right 0000 ++ updated digit list. Its root starts after ten transitions with b=1 and empty digits. Together with the flag toggle this gives a total positive-step return map.

All stated macro identities were tested for 20 carry depths, seven distinct arbitrary finite tails and all nonmaximal digits; all passed. The identities are derived from the exact transition tables, but no Lean proof is yet claimed or wired. Formalize using the existing V22Counter walk/strong-recursion/source bridge pattern; these two are high-priority low-risk next leaves.


## m8, m9, m11 shared four-cell counter (candidate)

Let P(d,s)=[lo(d),lo(d),lo(d),hi(d)]++s. Root for m8/9: C1, blank left, full right 11++digits. Root for m11: E0, blank left, full right 01++digits. The sampled return maps on root prefix ++ P(3)^k ++ P(d) ++ s, d=0,1,2, are root prefix ++ 0^(4k) ++ P(d+1) ++ s. Step counts m8 = 8k+20 (d even) or 8k+14 (d=1); m9 = 8k+18 or 8k+14; m11 = 8k+14 for all. All 450 samples (three machines, ten carry depths, three nonmaximal digits, five tails including blank) passed exactly. This is computational discovery, not yet a parametric proof. Derive the four-cell sweep and reset via exact macros and source bridge. Entry from blank m8/9 at C1 after 2 transitions, m11 at E0 after 4.
