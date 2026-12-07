# F224 / H074: pending-three transport and guarded affine counter cycles

This is an exact extension of the run map in [Agent40's F224 dossier](../agent40-f224-run-clock/README.md), for the still-open Raw131 literal `1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC`. The theorem below concerns the source-accepted macro map, not a completed authentic root safety proof.

## Pending-three transport

Write S for the successful run map, C for its primitive clock, A=(3,1), B=(4,1), Z=(0,1). Let T(U) be the same run-map output with three additional initial ones in the emitted bit string; equivalently add 3 to its first output run. If S(U) is undefined then T(U) is undefined. Give T the clock C(U), since pending ones change neither scanned input nor terminal cost.

For every word Q of A and B tiles and arbitrary finite run list U,
[
T(QU)=Q T(U),\qquad C(QU)=16|Q|+C(U).
]
Here and below equations for successful outputs require the relevant child map defined; undefined child maps give undefined parent maps. In the exact scanner, an ordinary pair emits its alternating word followed by 111. Incoming pending count 3 makes the first completed run of an A equal 3 and of a B equal 4; the following completed run is 1 and the new pending count is 3. Hence each tile is copied. This is a scanner identity, not a bounded-word observation.

For m>=1 and arbitrary U, S(A^m U)=Z A^(m-1) T(U) at clock 16m+C(U). Since Z emits 111 without a zero, S(Z A^(m-1) V)=A^(m-1) T(V), at clock 8+16(m-1)+C(V). Therefore if U_i=T^i(U) is defined through i=2j, then for every 0<=j<=m,
[
S^{2j}(A^m U)=A^{m-j}U_{2j}.
]
The exact total primitive clock is
[
32mj-16j^2+8j+\sum_{i=0}^{2j-1} C(U_i).
]
This removes the clean-queue restriction: U can contain arbitrary defects. In particular S^2 does not merely rotate a clean queue; it evolves its entire far defect by T² while decrementing the head A count. A prefix of ordinary tiles in U is frozen under T. For a terminal suffix [3], T([3])=B[3], giving the known clean queue formula as a special case. For the empty terminal suffix, T([])=[3,3] and T([3,3])=AA, giving T²([])=AA and an exact two-step cycle modulo frozen tiles.

## Compressed affine replay

Represent maximal same-type ordinary tile spans by (type,count) and all remaining individual runs as literal singleton chunks. In a scan an ordinary block of length n emits its first tile adjusted for incoming pending ones, then n-1 unchanged tiles, with pending 3, at cost 16n. A terminal consumes at most four individual runs. The untouched remainder is copied. All block counts are manipulated only by addition, subtraction of one, and comparison with zero; primitive clocks are affine functions of these counts along any fixed branch sequence.

Consequently, a repeated compressed skeleton alone is insufficient to pump. Given concrete states x and y with the same skeleton, set d=y-x on tile counts, keeping literal counts fixed. Symbolically run the exact transition for P sweeps on x+k d with k a nonnegative integer. At every branch with affine count a+b k, intersect the current domain with the positivity or zero constraint for the branch selected at k=0. If the result is exactly x+(k+1)d and the domain is 0<=k<=K, every such cycle is certified. If the domain is unbounded, this proves all-time nonhalting from the authenticated x. Otherwise, starting at y (k=1), N<=K cycles may be skipped, with exact endpoint x+(N+1)d and clock N*c0+c1*N(N+1)/2 for one-cycle clock c0+c1*k.

[affine_cycles.py](affine_cycles.py) implements the exact scan and this guard certificate. It is an executable paper-level derivation, not a Lean theorem. The program treats a zero-count branch at the base with nonzero slope conservatively (only k=0), never assumes branch stability merely from two samples, and checks the symbolic endpoint and slope.

## Diagnostics and limits

The compressed scanner was compared with the literal run map on all 19,531 run lists of lengths 0 through 6 over 0..4, including undefined transitions. The affine scanner was compared at up to four admissible parameter values on 3,125 length-five run lists. From the authentic seed [3] at clock 9, a 100,000-call work budget reached sweep 127,492, primitive clock 8,425,679,865, including 29,712 skipped sweeps on periods 4,16,64. These are diagnostics, not a global decision. No unbounded pump was found. The earlier repeated skeleton at sweeps 941 and 7598 remains an unproved variable-duration recurrence; it must not be interpreted as a fixed-period pump.

Next target: symbolic variable-duration loops with a second parameter for the cycle iteration and exact linear branch guards; use these to attempt a parametric return, rather than extending finite replay or repeating generic DFA synthesis.
