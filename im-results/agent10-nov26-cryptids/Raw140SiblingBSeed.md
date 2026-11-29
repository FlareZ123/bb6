# Raw140 complementary B-bank seeds

The source-checked module [Raw140SiblingBSeed.lean](Raw140SiblingBSeed.lean) gives universal B-phase entry laws for six unresolved one-hole siblings of the Raw140 three-hole subparent. Write B(p,n,s) = BR(5^p,(644)^n tailB(s)) and K(a,k,n,s;X) = AR(3^a 5^k X,(644)^n tailB(s)), with the block and tail conventions of [Raw14037SixBank.md](Raw14037SixBank.md). The following are positive-time reachabilities (arbitrary left frame X may be retained behind the displayed bank).

| Variant | Input | Output (X empty) |
| --- | --- | --- |
| 31 | B(p+1,n+1,s) | K(3,p+1,n,s;[]) |
| 46 | B(p+1,n+1,s) | K(3,p+1,n,s;[]) |
| 85 | B(p+1,n+1,s) | K(2,p+2,n,s;[]) |
| 35 | B(p,n+1,s) | K(3,p,n+carry(s),rho(s);[]) |
| 41 | B(p+2,n+1,s) | K(5,p,n+carry(s),rho(s);[]) |
| 45 | B(p+2,n+2,s) | K(8,p,n+carry(s),rho(s);[]) |

All six hold for arbitrary n and all six B tails. The first three use exact costs 13, 15, 9; the others compose exact finite framed exits with the unbounded word bounce. This removes the need to rediscover variant-sensitive B entries when applying the shared K-bank drain in Raw14037BRight.lean. It does not establish a closed whole-orbit invariant or a Cover.

Validation: Lean 4.36.0-rc2, original-source dependency bundle from artifact 15220415544, current Raw140Framed source. All six exported theorems compiled with only propext, Classical.choice, Quot.sound. Source commit aca9789b93c1b3f9d7171cf6cc929c15177fe356.

Next: join the K low-bank exits to the A and C phases, respecting the sufficient-bank inequalities; 43/74 need a distinct marker-1 entry family.
