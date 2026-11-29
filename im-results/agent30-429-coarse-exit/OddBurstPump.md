# #429: exact odd-burst returns and same-section pumping

**New general accelerator theorem.** For X=16^m and W(d)=72X+d−12m−6, d≥6, d≡2 mod4, let D=d·16^j and C=72X−9+d+24j. Whenever

    4D+57 ≤ C,    C+3 ≤ 16D,    32D ≤ 5C+75,

the exact transition count L=4m+4j+7 takes (0,W(d)) to (0,W(d+Δ)), where Δ=12m+24j+36. This covers in particular 5X≤D≤10X for 1≤m and j≤m; the actual guard is wider. Arbitrary repetitions need only check the first and last starting deviations. Unlike the earlier six-step eleven-section evacuation band, this is a direct zero-to-zero translation.

[BB429OddBurstPump.lean](BB429OddBurstPump.lean) also proves the all-odd-length F-burst theorem: from phase (u,u+12+d) after Oe,F, let R=3u+d+26+3t and A=2^t(u+9−d). If t odd, 2A≤R+6, R+12<4A, and the original Oe,F guard holds, then t+3 transitions reach (0,R+10) if t≡1 mod4, or (11,R−2) if t≡3 mod4. The proof uses exact source section_burst and even_exit, including the d=1 reset branch. This gives a general safe-exit family rather than a single word.

The true blank accelerator trajectory enters the new band: [BB429OddBurstRoot.lean](BB429OddBurstRoot.lean) gives axiom-free root_entry at time 4370, m=2,d=150, and root_second_entry at 4846, m=2,d=2538. The symbolic pump produces the known d=234 checkpoint at 4389 and fifteen consecutive returns at time 5071,d=3438 (zero counter W=21840). These are authentic accelerator checkpoints; no new original raw-TM bridge or all-time decision is claimed.

**Verification:** local Lean 4.36.0-rc2 compiled the two new modules against exact relevant declarations from BB429Rank, BB429LowReturnBand and BB429LowBoundary (including checked cycle, section_burst, cycles_to_boundary and two_step proofs); full unchanged-module dependency closure has not been run. All non-finite exports report standard axioms only; the root entry equalities use kernel decide and no axioms. Local git clone failed with DNS error, so source slices were transcribed from connector reads. Reuse the existing manual resonance workflow or compile the three unchanged dependency modules followed by the two new modules, using their directories in LEAN_PATH.

**Next decisive application:** the odd first-resonance sector with leading odd base-four digit has a candidate second-resonance normalized D/X band near 5–10 rather than the previously proved 1.5–2.5 range. Use cycle_one_test in its true-phase endpoint; do not infer all-time blank survival from these local bands. The exact midpoint cancellation also simplifies the previous error bounds: the resonant relation 216B=72F−d−54 cancels the large dF terms, leaving a d²/6 term and O(Fs) error. This suggests an improved scale threshold rather than m≫dF; derivation and physical closure remain to be completed.
