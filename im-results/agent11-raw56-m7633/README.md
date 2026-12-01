# M7633: kernel-checked nonhalting by arbitrary-tail prefix pumping

**Solved internal leaf.** Exact literal `1RB1RA_1RC0LE_0RD1RF_1LD1LE_0RA0LB_---0RB`, index 7633 of the frozen Raw56/E1=0LB open roster. The only missing transition is F0. This proof applies to every compatible completion. It is not a new community holdout decision or by itself an accepted parent Cover.

## The proof

Use B0 configurations with left word nearest first, including the scanned zero in the zipper's left list, and right list empty. Encode a run vector by concatenating `1^a0` for each entry, in nearest-first order. Let

- P = (1,3,3,3,3,3,3,3,2,9,7,10,16,10,11,7,8,4,6), 131 bits;
- Q = (6,9,13,12), 44 bits;
- X = (12,18,15,8,10,20,7,11,12,6,8,4,3,3,9,7), 169 bits.

From the authentic blank start, after 28015 steps the configuration is exactly B0 with left word P++X and right empty. For **every** binary word T, 5122 primitive steps take B0(P++T,empty) to B0(P++Q++T,empty). The proof of the latter runs the guarded primitive simulator on P with no unknown suffix, refusing every step whose left list is empty, then applies the arbitrary-left-frame theorem. Hence the guarded finite trace proves a universal tail identity, not merely two sampled trajectories. Inductively the configurations B0(P++Q^n++X,empty) occur at steps 28015+5122n for all n. Since all steps use defined transitions, every compatible completion is nonhalting.

[Raw56LB7633Pump.lean](Raw56LB7633Pump.lean) contains the final theorem `BB6.Agent11Raw56.LB7633.never`. It imports [Raw56LB7633Core.lean](Raw56LB7633Core.lean), which defines the literal and the exploratory run-map lemmas. Both exact blobs were locally kernel-checked with Lean 4.36.0-rc2 (b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a), using the accepted original-source artifact 15160313745 (ZIP SHA256 6513147b3929ab6b707225b6592a882025e234d498ed8baca40216489b469b3d). No sorry, native_decide, or extra axioms. The final theorem printed only [propext, Quot.sound]. The 28015-step entry is split into fourteen 2000-step kernel-decided segments and one 15-step segment. Local elapsed 6:01, peak RSS 1.91 GB.

```sh
export LEAN_PATH=/path/to/a1-raw56-root-consumer:$PWD
lean -o Raw56LB7633Core.olean Raw56LB7633Core.lean
lean -o Raw56LB7633Pump.olean Raw56LB7633Pump.lean
```

Source blob IDs: core ab155b5195df307add8930e81f7d7f1c81022353; pump 94f4282224e9a41a99e9e2d42d18a90ffbec0616.

## Discovery

The exact B0 first-return map (below) reduced the run to two stacks. On right-empty sections we searched for a repeat of the *actually touched* left prefix, with an insertion between the prefix and untouched tail. Section 3079 at primitive step 28015 and section 3653 at step 33137 gave the witness above; the minimum left-stack depth determines the maximal touched prefix. This is stronger than looking for equal full configurations or translated cyclers. The guard then verifies the finite bit-level witness without relying on the compressed simulation.

The previous parent workflow 46325182866 failed in certificate shards 1 (runner shutdown) and 4 (M16170 row check). Thus the formerly reported singleton residual was a mathematical target, not an accepted parent reduction. M16170 needs the repaired reachable-state closure and both failed shard checks before parent assembly. Do not equate solving this one literal with a global canonical count reduction.

## Earlier exact run-map derivation (retained for reproducibility)

## Exact map

Represent a B0 section by left runs L=(a,S) (nearest first, a>=0, S positive, one separating zero between runs; (0,) denotes blank) and right records R=((z,y),T), including the scanned zero, with each record 0^z 1^y, z,y>0; empty R denotes an all-zero right side. Ignore trailing blank padding. Use Z_j(R) to add j to its first zero run, with Z_j(empty)=empty; canon(S) is S if nonempty, else (0,).

* z=1,y=1: after B0,C1 the undefined F0 is reached at +2. This is the sole hole case.
* z=1,y=2: (0,a+2,S;T), cost 3.
* z=1,y=3: (1,a+2,S;T), cost 6.
* z=1,y>=4: (a+2,S; (3,y-4),T), cost 8. For y=4 omit the zero-length one run, replacing the right by Z_3(T). The eight steps are B0,C1,F1,B1,E0,A0,B1,E1. In particular this is not a five-step return.
* z=2: perform B0,C0,D1,E0, entering A on the first one of 1^y with preceding separator and left beyond it (a+1,S). Apply Afinish below with k=y and right tail T; add 4 to its cost.
* z>=3 (or R empty): B0,C0,D0,D0,D1 replaces the first three zeros with three ones and enters E on the nearest left bit. If z=3, set k=3+y and T'=T; if z>3, k=3 and T'=((z-3,y),T); if empty, k=3,T'=empty. If a odd, alternating E1/B1 erases a ones, returns B0 on the separator, and gives (canon(S);(a+1,k),T') at cost 5+a. If a positive even, erasure ends E0; E0,A0 return B0 with (1,S;(a-1,k),T') at cost 7+a. If a=0, E0 enters A on first of k ones; apply Afinish(k,canon(S),T') and add 6.

Afinish(k,U,V) starts at A scanning the first of k>=1 ones with a preceding zero and left beyond that separator U. Scan k ones with A1, then fill the first zero with A0. Cost k+1 so far. If V is empty or starts with a zero run >=2, return B0, left (k+1,U), omitting blank U, and decrease first right zero run by 1 (or leave empty). Otherwise V starts (1,y), and B is on the first one of the next run. Erase n=k+2 ones using alternating B1,E1. Let V' be ((1,y-1),tail) if y>1, or Z_1(tail) otherwise. If n even, return (canon(U);Z_n(V')) at total cost k+1+n. If n odd, E0,A0 add two steps and yield (1,U;Z_(n-2)(V')), omitting blank U.

Every return has positive finite primitive cost and preserves the left/right run shape. The literal short words and the unbounded alternating erasure/rightward sweeps establish the formulas for arbitrary untouched tails. Empty tails are infinite zeros. Thus by induction the blank orbit is nonhalting for every completion of F0 **if** its section orbit avoids (z,y)=(1,1). A finite prefix cannot establish this avoidance.

## Kernel-checked core

[Raw56LB7633Core.lean](Raw56LB7633Core.lean) checks the literal entry, hole and short branches and the variable-length return/scan identities in the repository's original `SweepPumping.run0` semantics. It imports the accepted original-source artifact 15160313745 (ZIP SHA256 6513147b3929ab6b707225b6592a882025e234d498ed8baca40216489b469b3d). Locally compiled with Lean 4.36.0-rc2 (b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a) using `LEAN_PATH=<extracted>/a1-raw56-root-consumer lean Raw56LB7633Core.lean`. The printed axiom sets are [propext] for hole_undefined and [propext, Quot.sound] for tripleOdd, tripleEven, finishAZero, finishAEven, finishAOdd. No sorry or native_decide. The Python compressed representation and final orbit-invariant composition have not yet been formalized in this file. In particular, padding equivalence and authentic never lemma remain to be composed.

## Reproduction and concrete observations

`python section7633.py 500000` checks the map against a separate dictionary-based primitive simulator on 105575 deterministic prepared cases (including 20000 seeded random cases), then runs the exact blank-section orbit. At 500000 sections there were 4462303 primitive transitions. Head right one lengths were {1,2,3,4,5,6,9}; maximum head left run 19 and head right zero run 17. Singleton front cases were (a,z)=(6,3),(3,3),(1,4). The head danger prefix has not occurred in this finite sample. These are empirical observations only; in particular, arbitrary prepared left-only sections can hit F0 and cannot serve as an invariant.

Next: seek an inductively closed run-record language using the exact section map and multi-return treatment of singleton records, rather than rerunning unsuccessful primitive FAR/CPS portfolios. The current 0LB preparation has one unclosed exact table; do not close it merely because the community list omits the literal.
