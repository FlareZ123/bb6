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

## Marked B-counter for siblings 43/74

[Raw140BMarker.lean](Raw140BMarker.lean) supplies exact 9- and 11-step B seeds for the two completions and proves a different common-table high-bank law. Write L(p,q,k,n,s;X)=AR(3^(p+1) 1 3^q 5^k X,(644)^n tailB(s)). Then

`L(p,q,k+3,n+2,s;X) -> L(p+6,q+3,k,n+carry(s),rho(s);X).`

Consequently with j=(6n+rank(s)-1)/11 and k>=3j, the entire high phase reaches L(p+6j,q+3j,k-3j,n',s';X), n'<2, with exact residual rank 6n'+rank(s')=6n+rank(s)-11j. The variant-specific high43/high74 theorems compose the initial seed and common drain, so no variant-dependent row is needed beyond the seed. Local original-source Lean RC2 passed; all exported theorems use only standard axioms. Commit efe8f7f7aeb1ae5ca6f6c672dcdc845852f373a5.

### All twelve low marked-B exits

The checked generator [generate_raw140_marker_low.py](generate_raw140_marker_low.py) (commit 607c99763364b79d2f3c2313cd93d86a6db78592) emits a module Raw140BMarkerLow.lean. Each ordinary row below has input AR(3^(p+2) 1 3^q 5^j X,R) and output EL(X,1^(q+a) 5 1^(p+b) 5 T), for **all** p,q,X. The cost is in primitive steps, with P=p+q.

| R | j | a | b | T | cost |
|---|---:|---:|---:|---|---|
|62|2|3|0|215|47P+258|
|64|3|4|2|42|69P+447|
|6221|2|3|0|2222|47P+280|
|6421|4|5|4|42|91P+730|
|6405|4|5|4|42|91P+720|
|62542|4|—|—|exceptional|66P+1084|
|64462|4|—|—|exceptional|66P+1066|
|64464|4|5|4|215|91P+772|
|6446221|4|5|6|42|91P+784|
|6446421|6|7|6|215|135P+1480|
|6446405|6|7|6|215|135P+1468|
|64462542|5|6|6|215|113P+1135|

Both exceptional rows instead return BL(3^(p+1) 1 3^(q+3) 5 X,23 2^7 31). All twelve generated Lean theorem bodies compiled in 4.36.0-rc2 against the original source bundle (artifact 15220415544) and the committed high-marker module; axioms exactly [propext, Quot.sound]. Generation is deterministic and proof-producing, not trusted simulation. Run the generator with stdout redirected to Raw140BMarkerLow.lean and compile after Raw140BMarker. These are complete low counter *routes given sufficient left bank*, not complete root-level decisions. Next: classify the double-ones bank and exceptional marked C counter.
