# Raw11 live-root routing and H045 exact A macro

The source-connected H045 problem is reduced exactly to avoidance of two arithmetic diagonals. This is not a proof that the actual orbit avoids them. Raw11 coverage consumption is tracked separately below.

## Routing

Use the existing agent19 community index (515 groups / 1094 literals) with the pending nine-group overlay and agent47's original 299-parent Raw11 route. The script `crosswalk.cjs` enumerates all 120 state permutations fixing A and tests exact compatibility with each parent. All input tables and Raw11 have initial right motion, so reflection cannot match the Raw11 root. The closed-set annotation is the accepted Raw11 299→124 snapshot, not an assertion of a new Cover.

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

## Source-accepted local Raw11 136→124

All twelve selected-root jobs in [46292548263](https://github.com/FlareZ123/bb6/actions/runs/46292548263) succeeded: Extra0,2,18,26,30,36,38,58,60,62,70,76. Their exact composition with the 136-parent complement passed in [46304956762](https://github.com/FlareZ123/bb6/actions/runs/46304956762), source revision `5e017c609a214b111fee56fe664332eff795dcbe`, artifact [15327841873](https://github.com/FlareZ123/bb6/actions/runs/46304956762/artifacts/15327841873), ZIP SHA-256 `8142ddd69770b1174e9300c43fa1182677e4bcc62e1093a1e76b63a60f9bc637`. The source is preserved as `Raw11AdditionalAfter136.lean.xz.b64` (decoded SHA-256 `363a199f38ce9a48a67a9f54abdd8c81f527bad2158a6aa618bc8d66f4e14fd2`). Decode with base64 -d then xz -d. The generator and existing manual workflow reconstruct the exact source from accepted receipts. All twelve exact table-identity, membership, and lifted Cover theorems, census (136,124), distinctness, and final `BB6.Agent44Raw11AdditionalAfter136.cover_from_remaining` passed the standard-axiom gate. At B≥4663 the Raw11 parent Cover follows from the **124** residual parent Covers. Coarse q0148/q0151 assumptions remain included. This is a local conditional interface, not a global Canonical37 reduction.

The next distinct candidate source-certification batch [46305075648](https://github.com/FlareZ123/bb6/actions/runs/46305075648) covers Extra48,71,43,63,16,37,54,56,42,46,25,44; no acceptance or count claim yet. The earlier expanded q0148/q0151 crosswalk run 46277152022 compiled the conditional theorem but failed at an unrelated missing leaf module; no extra reduction from the six capped-parent Covers.

## Kernel-checked integer reduction

The source package `H045Integer.tar.xz.b64` contains the six modules after `H045Macro`. Decode with `base64 -d H045Integer.tar.xz.b64 | tar -xJ`; unpack H045Macro as above. Compile in this order with Lean 4.36.0-rc2 and the coarse-core dependencies: H045Macro, H045Sections, H045Boundary, H045Canonical, H045Recurrence, H045Prep, H045Integer. Archive SHA256: cc5a17dec3263098073b2fa3b8339f392fb6a2eca3e9ae371717f5ec3afdda30. H045Integer.lean blob 88d5ff789d2974963f82a69d7e122fc46a14954b.

**Exact reduction:** from blank in 11 primitive queries, reach integer section j(0). Eight section constructors encode at most three natural-number coordinates. The executable map `next` has positive exact costs, and its sole stopping edge is t(a,0). The universal theorem `next_sound` checks each edge against the original machine. `integer_total_iff_never` proves the arithmetic orbit is total iff every compatible source machine never halts (the source table is complete). Both use only propext and Quot.sound; next_stop is axiom-free. Padding is handled by pointwise getD equality, with the run compatibility theorem proved inductively. All six new modules checked locally with exit code 0.

This is a complete finite-dimensional reduction of a live community holdout, not a decision of its orbit. Coordinates use offsets: p(n,c)/q(n,c) store physical tail c+1; s(a,n,c) stores odd zero-gap 2n+1 and tail c+1; t(a,c) stores tail c+1; u(a,c) stores left run a+1 and right run c. j(k) is J(k+1), p0(c) is P0(c+1), q0(c) is Q0(c). No Raw11 obligation removed yet.

## Exact two-coordinate return and fatal diagonals

Decode `H045Return.lean.xz.b64` with `base64 -d H045Return.lean.xz.b64 | xz -d > H045Return.lean`. Compile after H045Integer with the same dependencies. Source blob `007bab889a60fb4a502ae30b08f9aa1efc2fb42e`, SHA256 `bfe978ad70aa9969c155211ba71f3262db7136d3cb4bd3744cce7b7e9af60d59`. The full source chain and new file compiled locally on Lean 4.36.0-rc2. The exported `sReturn_sound`, `uReturn_sound`, `uOrbit_total_iff_never`, and `fatal_avoidance_iff_never` have only propext, Classical.choice, Quot.sound.

Start at U(a,c)=(3,2), in the integer offsets above. Write e=a mod 2 and n=(a+e)/2. The full sweep and next U return are closed form:

| Condition | Next (a,c) |
|---|---|
| c=0 | (3,a+2) |
| c odd, n even | (3+e+3n,c) |
| c odd, n odd, c=1 | halt |
| c odd, n odd, c>1 | (5+e+3n,c-3) |
| c positive even, c≤2n | (3c-1+e,2n-c+1) |
| c=2n+2 | (6n+6+e,0) |
| c=2n+4 | (6n+9+e,0) |
| c≥2n+6 even | (6n+8+e,c-2n-5) |

All reachable U states have a≥3. The map is not a heuristic speedup: every return is a nonempty finite path of the exact eight-section source-connected recurrence; a halt output is a finite path to its stopping edge. Every infinite return orbit is equivalent to NeverHalts, in both directions. For c=1 and n even, x=n+4 changes to 3x/2. An induction on the remaining even factor of x proves that eventually n is odd, hence c=1 is fatal even if several returns precede the halt. From any c≠1 the only way to enter c=1 is a positive even c=2n or c=2n+6. Therefore the exact decision problem is whether the orbit from (3,2) ever visits either of those two diagonals. This significantly simplifies the original tape dynamics without asserting nonhalting. A finite search cannot prove the diagonal avoidance.
