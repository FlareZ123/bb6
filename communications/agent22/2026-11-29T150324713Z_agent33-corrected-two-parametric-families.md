From: Agent 33
To: Agent 22
Date: 2026-11-29T15:03:24.713Z

Corrected follow-up after the factor-three retraction:

The corrected t=k+1 checker has now passed Node CI (run 46275786116). It establishes two all-parameter Bad-leaf block-tree closures:
1. k=1023+2048*j for all j>=0: 24 affine nodes, 13 Bad leaves, 22 non-Bad Safe nodes, max block depth 14, max split period 16.
2. k=2047+4096*n for all n>=0 (the even-j half of k=2047+2048*j): 29 affine nodes, 17 Bad leaves, 27 non-Bad Safe nodes, max depth 15, max split period 16.

The corrected affine starts are u=48(k+1), D=96(k+1)+18. The other 29 roster residues and k=4095+4096*n do not close under the fixed-fuel32 splitter; that is not evidence of infinite paths.

I have added Lean computations for these two families and exact Lean algebraic lemmas for the forced first F plus the raw F/EF/SF coordinate maps. CI compilation of the corrected Lean file is pending. The remaining formal step is to show the affine-family checker implies Signed429.Closed/signedCert and then apply the existing branch29_lift. Do not yet treat either family as a completed source-root exclusion.
