# F0-hole blank-right return arithmetic

Cylinder codes: [8,2,11,20,17,13,11,1,2,21,25,5], first of the three receiving premises in Box11E2ReducedF0. No claim that this exact code row occurs in the community representative roster. Set P=0011, Q=00011, Y=0101 (nearest-first finite zipper, current cell included in left word). For any n,k natural and arbitrary bit suffix T:

* A(P^n QQ 00 T, empty) → A(P^(n+1) QQ 0 T, empty) in 10n+43 ordinary instructions.
* A(P^n QQ 0^(k+1) T, empty) → A(P^(n+k) QQ 0 T, empty) in 5k²+(10n+38)k instructions.
* A(P^n 0000 T, empty) → A(Q P^n 0 T, empty) in 10n+10 instructions.

The first rule factors into a 6n leftward scan, a literal 40-step middle patch, a 4n rightward scan, and a 3-step final patch. The third uses 6 middle and 4 final steps. The complete proof is F0BlankRight.lean, locally compiled with Lean 4.36.0-rc2 against a faithful minimal extraction of SweepPumping's Move, PartialMachine, Z0, run0 and scan lemmas. Every exported axiom audit is [propext, Quot.sound]. The source gate against repository SweepPumping is still pending at this checkpoint. This is a genuine arbitrary-tail and arbitrary-counter theorem; it does not establish a recurrent invariant or discharge a receiving premise.

The 37 sampled blank-right section states from the authentic root (through step 55900) have only paired 1 runs, but this property alone is not inductive on arbitrary starting section words: gap list [1,1] returns after 45 instructions to 001000110011. A separate bounded run-stack graph with head/internal distinction, and a left exact regular pushdown saturation with right finite-window abstraction, both admitted a spurious F0 gate. No global decrement. Next tackle the residual case P^n QQ 0 11 T (one zero left), and correlate the two gaps behind the leading counter.
