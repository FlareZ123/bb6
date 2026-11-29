# D0=10 exact child census and new growth certificates

All eleven C1 children of Raw139 D1=0RD/D0=10 were searched by the existing pinned two-stage certificate census (core artifact from CI 46137436779). The table records the initial candidate census; C6 and C19 now have independent complete source-gated Covers. All initially open leaves have explicit mathematical resolutions.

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

## Periodic binary-word sweeps: all nine long first arrivals kernel-checked

D1WordSweep.lean and gen_word_arrival.py implement exact packed replay of any repeated binary word whose scan returns to the same state and has uniform direction. The scan determines every emitted bit; the geometric sum gives the exact packed tape and cost. Lean proves scan_sound and repeat_sound by induction, then checks every selected action and every intermediate state. This does not rely on heuristic compression or native evaluation as a trusted oracle. The checker and generator are pinned at [7ce87814](https://github.com/FlareZ123/bb6/commit/7ce878140c86db0037c3d836b21f81b52d6ca91f) (source blobs f75622408322e0fe9d7829d1f33d21c441c0d755 and cc81673a5412698df0a5d67cadeb3c863e27f29f).

All nine formerly open finite-arrival cases have locally checked Cover proofs using Lean 4.36.0-rc2 and the accepted core 15260471999 plus D10C6 extra checker sources. Every Cover has exactly [propext, Classical.choice, Quot.sound]. H283 also has a checked sharp weighted bound 38777. The table records the primitive steps, compressed actions, and primitive steps left in raw replay.

| C1 | ID | Arrival | Hole | Bound | Actions | Raw |
|---:|---:|---:|---:|---:|---:|---:|
|0|283|38776|8|40000|1238|3054|
|2|1587|30622|10|40000|557|1420|
|2|2903|30566|10|40000|533|1460|
|2|2905|30614|10|40000|557|1412|
|2|2907|33166|10|40000|613|1495|
|16|592|315494|10|320000|1428|321|
|18|1031|56842|10|60000|799|1938|
|18|1935|32065|10|60000|613|645|
|18|3060|30614|10|60000|557|1412|

Exact tables are in the C0, C2, C16, and C18 resolution manifests. The source gate now uses this generator for arrivals at 20000 steps or longer. The H592 proof took about 4.39 s on the local container, rather than replaying 315494 primitive steps. These are individual leaf Covers; branch closure still requires all prefix-tree leaves and the exact parent proof.

## C19 H1381: recursive gap doubling proves nonhalting

The last genuinely unclassified initial D10 leaf, H1381, is the partial table
`[7,1,11,24,14,19,10,13,20,16,23,3]`. Only B1 is unassigned. A 100-million-step live trace and failed expanded n-gram/block-FAR searches are superseded by an exact proof for **all compatible completions**.

Let B(L,R) be the state-B configuration, L nearest-first excluding the head, R nearest-first including the head, with implicit zero padding. Write O(j)=1^j and Z(j)=0^j; arbitrary tails are L,W, and l>0. The growing-gap and popping-gap macros are

    G_m: B(O(l) Z(4m) L, Z(10m-3) O(2a) 0 O(2b) 0 W)
         -> B(1 Z(4m-1+2a+2b) O(l+10m-1) L, W)
    P_m: B(O(l) Z(4m-1) 1 L, Z(10m-3) O(2a) 0 W)
         -> B(11 L, Z(l+10m-4) O(4m+2a) W).

For m=1, these are exactly three B returns, with raw costs 4l+6a+2b+61 and 3l+4a+50 respectively. The key simultaneous induction is
`G_(2m)=G_m;P_m;G_m` and `P_(2m)=G_m;P_m;P_m` with the explicitly transformed arguments in the source. After the first two macros, the right prefix is Z(10m-3) O(4m), contiguous with the original suffix; the third macro absorbs that generated run. Consequently both macros hold at m=2^k with live length at least 3^k. The padded blank configurations are proved equal to the actual blank under the original embedding. One A0 transition enters the growing-gap macro at every k, giving arbitrarily long original computation prefixes. B1 is never reached.

[D1H1381.lean](D1H1381.lean), source commit [95cb5bb5](https://github.com/FlareZ123/bb6/commit/95cb5bb5ecdf57ea59bea4965e0fcfd6a005be61), was compiled locally with Lean 4.36.0-rc2 against core artifact 15260471999 (source gate 46137436779). Source SHA256: 143381387989482de38490c248584a2aa01a680a95173cdf94f0b279dec48fa0. The theorems `BB6.Agent6H1381.never` and `cover` have axiom profiles [propext, Quot.sound] and [propext, Classical.choice, Quot.sound] respectively. The C19 generator now consumes that proof via the exact-table resolution manifest. The complete C19 source gate passed in [46267179074](https://github.com/FlareZ123/bb6/actions/runs/46267179074), retained artifact 15314409010. It establishes the full D10C19.cover at weighted bound 40000.

## Source gates

The manual agent6-raw139-d10.yml workflow takes a pinned source SHA, accepted core run ID, C1 code, and weighted bound. It reconstructs complete prefix-tree proof modules, independently checks every finite certificate and exact root, and rejects sorryAx/ofReduceBool.

Accepted complete child Covers: C6 (CI [46260505441](https://github.com/FlareZ123/bb6/actions/runs/46260505441), artifact 15311051197) and C19 (CI [46267179074](https://github.com/FlareZ123/bb6/actions/runs/46267179074), artifact 15314409010), both at 40000. C6 is integrated into the source-accepted 81-frontier; C19 is independently accepted and awaits composition. Previous C0 and C3 gates were interrupted by runner shutdown, not a mathematical counterexample. Fresh C0, C16, and C18 gates were dispatched with the exact periodic-word checker at source 7ce878140c86db0037c3d836b21f81b52d6ca91f and bounds 40000, 320000, 60000 respectively. Await full acceptance before claiming their parent closure. The 40000 gates suffice for C0, C2, C3, C6, C19; C16 and C18 need the larger listed bounds.
