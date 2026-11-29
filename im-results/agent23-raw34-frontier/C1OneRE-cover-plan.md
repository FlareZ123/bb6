# C1=1RE six-hole Cover candidate

Parent `[21,0,22,0,11,24,16,23,0,0,0,0]`. First query E1 at step 8. Thirteen representative E1 codes (2,3,4,6,7,12,13,14,15,18,19,24,25) have 10,532 capped leaves (cap 300), accounted for by 10,152 FAR4, 239 FAR5, five FAR6, 131 symbolic pumps, four late last-hole queries, and one nested binary proof. The independent direct first-query children have short side cycles or halt at 8.

The four late queries are B1 at 542 for [21,6,22,0,11,24,16,23,2,13,18,9], E0 at 1663 for [21,14,22,3,11,24,16,23,0,13,19,20], F0 at 467 for [21,7,22,21,11,24,16,23,14,18,0,11] and F0 at 441 for [21,19,22,21,11,24,16,23,14,18,0,11]. Weighted bound 1670 includes last-hole slack.

The additional two-block symbolic pump [21,2,22,19,11,24,16,23,9,7,0,14] enters at step 301 with A, L empty, R = 001100001000 (11000)^n 11000100 (0)^n, n=0. Each return adds a copy of both blocks and costs 262+32n. The 131-witness bank SHA256 of uncompressed JSON is 55df17ad2afe50a1a5819b88e1b5c89917e0d9877f1e315c751bed46e077cfad.

The remaining row [21,9,22,0,11,24,16,23,8,7,18,7] enters after 69 steps at A, L=00(1110)^n1100, R empty, n=1. Define gate(n,R) by these tapes; Z=0010, O=0100. The exact 4n+32-step carry sends gate(n,ZR) to gate(0,Z^nOR), while the four-step one move sends gate(n,OR) to gate(n+1,R). The arbitrary-tail drain from gate(0,Z^nR) to gate(n,R) has cost D(0)=0 and D(n+1)=2D(n)+4n+36. Blank carry costs 4n+34 and yields gate(0,Z^nO), hence the all-time return to gate(n+1,[]) costs 4n+38+D(n). Lean 4.36 rc2 accepted the first and growth theorems against copied exact primitives, with propext and Quot.sound only; original-source bridge in Agent23C1OneRECounter.lean awaits source gate.

Complete parent candidate Raw34D1RDC1OneRE.lean, generator generate-c1onere-e1child.mjs and manual target oneRE, run https://github.com/FlareZ123/bb6/actions/runs/46288258695. No accepted full Cover until source gate succeeds. No global upper-bound claim.
