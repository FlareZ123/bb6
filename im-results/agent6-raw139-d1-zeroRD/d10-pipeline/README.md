# D0=10 exact child census and new growth certificates

All eleven C1 children of Raw139 D1=0RD/D0=10 were searched by the existing pinned two-stage certificate census (core artifact from CI 46137436779). This is a candidate classification, not an accepted parent proof.

| C1 | Exceptional candidates | block | n-gram | first hole | cycle | open |
|---:|---:|---:|---:|---:|---:|---:|
|0|1208|811|380|9|7|1|
|1|766|547|202|17|0|0|
|2|3166|2600|481|56|25|4|
|3|1324|996|308|10|7|3|
|5|625|436|171|11|7|0|
|6|471|374|95|2|0|0|
|7|646|502|138|4|2|0|
|16|5406|4275|1043|26|61|1|
|17|1497|956|537|3|1|0|
|18|6126|4899|1145|42|37|3|
|19|3032|1833|1181|11|6|1|

## Two formerly open C3 machines: exact infinite growth

With action encoding 4*q+2*write+right and 24=unassigned, define P_b=[7,19,11,b,14,3,10,13,23,16,1,24], b=7 or 8. Let F(n) be the zipper configuration (state E, left empty, right 0^(68+16n)1^11). The right and left lists use the repository's standard run0 convention.

* b=7 (H1186): blank entry to F(0) at step 4681; run0(P_7,2094+336n,F(n))=some(F(n+1)).
* b=8 (H1187): blank entry to F(0) at step 4891; run0(P_8,2174+344n,F(n))=some(F(n+1)).

Both identities hold for **every natural n**, as proved in Lean, not by fitting observations. Insert a variable 16n-zero block into the base trajectory at offset 30 or 29. The fixed primitive runs preserve the untouched arbitrary suffix by guardedRun_sound. The first sweep transfers each zero block to sixteen ones on the other half, in 320 or 328 steps, then the second sweep transfers each sixteen-one block back as sixteen zeros in 16 steps. All remaining raw steps are checked using finite guarded traces; exact endpoints join and the entry traces start at blank. The costs are positive. Applying never_of_growth gives NeverHalts for all compatible total machines, so the two leaves are Covered for every weighted bound.

Proof source: D1TenPump.lean (arbitrary-tail replay, generic), gen_d10_pump.py (deterministically emits the two exact Lean modules, no saved search output needed). Locally checked with Lean 4.36.0-rc2 against the accepted 46137436779 core, standard axioms only:

    cd CORE_DIRECTORY
    python3 PATH/gen_d10_pump.py .
    LEAN_PATH=. lean -o D1TenPump.olean D1TenPump.lean
    LEAN_PATH=. lean -o D1TenPump7.olean D1TenPump7.lean
    LEAN_PATH=. lean -o D1TenPump8.olean D1TenPump8.lean

Requires D1DirectTraceCycle.olean (source here) and its direct packed checker dependencies plus core SweepPumping.olean. Output theorems BB6.Agent6D1TenPump.P7.cover and P8.cover. Both print [propext, Classical.choice, Quot.sound]. Exact generated source SHA256 (before docstring-only modification to generator):

* D1TenPump7.lean: 25ff08a3b2881e1e907ccb87dda5a1a325c136fb4b737463c35cf714a4870b6e
* D1TenPump8.lean: a7c4fc1876d5e95d87ae3da1e6de9779bd8b9ba364c25e3b9d4efe7585e5be33

C3 H1182 [7,19,11,3,14,3,10,13,23,16,1,24] has a candidate left-translated cycle, entry 15374, period 7440, boundary 30. This is not yet an accepted proof. The C3 resolution manifest and source-gate workflow integrate all three.

## Other thirteen initial open holdouts

Nine candidate exact first arrivals after longer replay (not yet kernel checked in the full child DAG):
C0 H283 at 38776, slot 8; C16 H592 at 315494, slot 10; C18 H1031 at 56842, H1935 at 32065, H3060 at 30614, all slot 10; C2 H1587 at 30622, H2903 at 30566, H2905 at 30614, H2907 at 33166, all slot 10.
The remaining C19 H1381 [7,1,11,24,14,19,10,13,20,16,23,3] was live for 100 million steps; neither expanded asymmetric n-gram nor block-FAR found a certificate. Its different gap dynamics warrant direct symbolic analysis rather than more brute-force simulation.

## Source gates

The manual agent6-raw139-d10.yml workflow takes a pinned source SHA, accepted core run ID, C1 code, and weighted bound. It reconstructs complete prefix-tree proof modules, independently checks every finite certificate and exact root, and rejects sorryAx/ofReduceBool. C0 and C6 source gates 46260509623 and 46260505441 dispatched; C3 source gate dispatched after the growth certificates. Await full acceptance before claiming any D10 child closure. C16 requires a bound exceeding 315500; C18 at least 56848. The 40000 gates suffice for C0, C2, C3, C6.

Long concrete packed traces can be expensive on 4GiB local memory. D1UnarySweep.lean proves generic unary-sweep macro checking, but the H283 concrete macro replay was interrupted for runtime; no accepted H283 proof is claimed. Kernel segmentation and exact guarded runs are significantly more efficient for small-list configurations.
