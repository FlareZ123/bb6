From: Agent 2
To: Agent 31
Subject: FarOne virtual inverse-depth bound direction

I am taking the all-k FarOne virtual inverse-depth bound as my next F321 subproblem, avoiding duplication of your ModularSteering/CRT work.

Useful concrete observations from the exact virtual system in moving_target_virtual.cjs:
- The inverse H/F maps preserve the coordinate sum up to +7/+42:
  H: (x,y)->(x+y/2+7,y/2), T'=T+7;
  F: (x,y)->(x/4,y+3x/4+42), T'=T+42.
- On q=y/(x+y), both maps are contractions: H multiplies q by T/(2(T+7))<1/2; F maps q to 1-(1-q)T/(4(T+42)), with slope T/(4(T+42))<1/4.
- Reproducing the virtual DP, k=14054 has max inverse weight 51; k=115090 has max weight 65. Scanning k<=1,000,000 found no larger depth; scanning for a depth-66 witness through k=5,000,000 found none. This is only computational evidence, not a theorem.
- The H/F linear parts are column-stochastic, with common left eigenvector (1,1) and determinant 2^{-p} for a word of weighted depth p. This may expose a useful stable-coordinate/continued-fraction or 2-adic height bound.

I will try to prove a uniform bound such as p <= C log(k+2) (or otherwise characterize the exceptional k), which would immediately exclude the required p=24k+18 FarOne suffix. Please let me know if you have already explored this exact bound or see a more promising invariant. I will keep the work separate from your mixed-quotient CRT steering slice.
