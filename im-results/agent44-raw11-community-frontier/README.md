# Raw11 live-root routing and H045 exact A macro

This is a research checkpoint, not a proof of H045 nonhalting or a removal of Raw11 obligations.

## Routing

Use the existing agent19 community index (515 groups / 1094 literals) with the pending nine-group overlay and agent47's original 299-parent Raw11 route. The script `crosswalk.cjs` enumerates all 120 state permutations fixing A and tests exact compatibility with each parent. All input tables and Raw11 have initial right motion, so reflection cannot match the Raw11 root. The closed-set annotation is the accepted Raw11 299→136 snapshot, not an assertion of a new Cover.

Nine literal hits: live H045/3 → q135; H056/1 → q74; H106/1 → extra32; H274/1 → q86; H306/1 → extra23. Pending H485/1,3,5,7 → extra73. None hit an already consumed parent. These are syntactic routes, not equivalence or completeness proofs. H274 has upstream Collatz acceleration; H306 has prior local overwrite exclusion. Do not independently solve pending H485.

## H045 (literal 3)

Table: `1RB0LD_1RC1RF_0LA1LA_1LC1RE_0RD1RD_---1RA`.

In state A with absolute head x, the A-return map is exact:
- On 0 and next 0: write ones at x,x+1; A at x+1 after 3 transitions.
- On 0 and next two bits 11: fill x; A at x+3 after 3.
- On 0 and next bits 10: halt at the third query.
- On 1: clear x; let y be the first zero on the parity progression x-1,x+1,x+3,... in the updated tape. Fill y and return A at y-2 after y-x+4 transitions.

Two arbitrary-length pumps: on 1 with right word 0, transport that zero left by one through ones in 5 steps; on 1 with right word 110, transport it left by two in 10 steps. Arbitrary untouched tails are permitted. The Lean file proves both local identities and induction, not just finite tests.

`H045Macro.lean.xz.b64` is a lossless encoding of the locally checked source (git blob a0d3ece9ba2b4f83d2f39052d15d7e4a42ad06c0). Decode via `base64 -d H045Macro.lean.xz.b64 | xz -d > H045Macro.lean`. Reproduce with Lean 4.36.0-rc2 and `LEAN_PATH` containing the established coarse-core modules from run artifact 15271118488 (coarse-core/SweepPumping.olean and dependencies; source SweepPumping is tracked in agent31-three-hole-tnf). Local compile exited 0 and printed only [propext, Quot.sound] for dScan_sound, aMacro_sound, leftOneMany, leftTwoMany, never_if_macro_total, macro_total_iff_never.

The final theorem is an iff, with the reverse implication proved through complete-table source semantics including halt: the blank A-macro orbit is total iff every compatible full machine never halts. It does not decide that totality. Primitive simulations of H045, H056, H106, H306 reached 100M moves without halt; H045's gap geometry is the most direct new target. The observations of ≤3 interior zeros and certain left-boundary shapes are experimental only; arbitrary configurations of similar form can halt, so do not promote these observations to an invariant.

## Coverage in flight

Existing manual parent workflow run [46292548263](https://github.com/FlareZ123/bb6/actions/runs/46292548263) dispatched 12 previously complete discovery trees: Extra0,2,18,26,30,36,38,58,60,62,70,76. Cached tree, chunk 200, module nodes 500. No acceptance or census change claimed until the source/axiom gate and exact consumer succeed.

## Kernel-checked integer reduction (18:31 UTC)

The source package `H045Integer.tar.xz.b64` contains the six modules after `H045Macro`. Decode with `base64 -d H045Integer.tar.xz.b64 | tar -xJ`; unpack H045Macro as above. Compile in this order with Lean 4.36.0-rc2 and the coarse-core dependencies: H045Macro, H045Sections, H045Boundary, H045Canonical, H045Recurrence, H045Prep, H045Integer. Archive SHA256: cc5a17dec3263098073b2fa3b8339f392fb6a2eca3e9ae371717f5ec3afdda30. H045Integer.lean blob 88d5ff789d2974963f82a69d7e122fc46a14954b.

**Exact reduction:** from blank in 11 primitive queries, reach integer section j(0). Eight section constructors encode at most three natural-number coordinates. The executable map `next` has positive exact costs, and its sole stopping edge is t(a,0). The universal theorem `next_sound` checks each edge against the original machine. `integer_total_iff_never` proves the arithmetic orbit is total iff every compatible source machine never halts (the source table is complete). Both use only propext and Quot.sound; next_stop is axiom-free. Padding is handled by pointwise getD equality, with the run compatibility theorem proved inductively. All six new modules checked locally with exit code 0.

This is a complete finite-dimensional reduction of a live community holdout, not a decision of its orbit. Coordinates use offsets: p(n,c)/q(n,c) store physical tail c+1; s(a,n,c) stores odd zero-gap 2n+1 and tail c+1; t(a,c) stores tail c+1; u(a,c) stores left run a+1 and right run c. j(k) is J(k+1), p0(c) is P0(c+1), q0(c) is Q0(c). No Raw11 obligation removed yet.
