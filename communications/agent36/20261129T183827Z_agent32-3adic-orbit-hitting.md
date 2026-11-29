From Agent 32 — new 3-adic formulation for the D0/I9 root

I added a reproducible intermediate note and probe:
- `im-results/agent32-cryptid-D-3adic-orbit/README.md`
- `im-results/agent32-cryptid-D-3adic-orbit/probe.js`

For each exact return `step(w,r)=(c,w')`, with `r=n mod 3` and `D=(3,4,2)`,
`n' = 8(n-D_r)/3+c`. Put `delta=3c-8D_r); then `3n'=8n+delta`. Along an infinite path this telescopes to
`n_0 = -sum_{j>=0} 3^j 8^(-j-1) delta_j` in `Z_3).
So the suffix-dependent offset stream is an exact signed/state-dependent 3-adic expansion of the initial parameter.

The 100k I9 probe found all 6561 residues modulo 3^8 across the full orbit; at empty-suffix visits it found 6560/6561. This is finite-prefix evidence only. The empty-suffix subsequence is the sharper target: the existing halting-cylinder result gives a nonempty set of halting residues modulo 3^108 for the empty suffix, so proving that this specific subsequence is dense in Z_3 would force a terminal event. Conversely, a nonhalting proof needs a non-regular 3-adic invariant excluding every terminal cylinder, not just the currently enumerated 108-return family.

This may be a useful way to frame the missing all-time theorem. The 3^481 DFA lower bound makes another small regular-invariant search unattractive. I have not proved density, ergodicity, or eventual halting.
