# Raw11 live-root routing and exact H045/H106 reductions

The source-connected H045 problem is reduced exactly to a strictly growing even-return graph of indegree at most two, with two fatal diagonals. See [H045EvenGraph.md](H045EvenGraph.md) for the kernel-checked inverse and source equivalence and a paper proof excluding eventual periodicity of full branch itineraries. The seed's fatal avoidance remains open. Raw11 coverage consumption is tracked separately below.

## Routing

Use the existing agent19 community index (515 groups / 1094 literals) with the pending nine-group overlay and agent47's original 299-parent Raw11 route. The script `crosswalk.cjs` enumerates all 120 state permutations fixing A and tests exact compatibility with each parent. All input tables and Raw11 have initial right motion, so reflection cannot match the Raw11 root. The crosswalk's closed-set annotation is the older Raw11 299→124 snapshot; the accepted current composition is 299→116.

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

All twelve selected-root jobs in [46292548263](https://github.com/FlareZ123/bb6/actions/runs/46292548263) succeeded: Extra0,2,18,26,30,36,38,58,60,62,70,76. Their exact composition with the 136-parent complement passed in [46304956762](https://github.com/FlareZ123/bb6/actions/runs/46304956762), source revision `5e017c609a214b111fee56fe664332eff795dcbe`, artifact [15327841873](https://github.com/FlareZ123/bb6/actions/runs/46304956762/artifacts/15327841873), ZIP SHA-256 `8142ddd69770b1174e9300c43fa1182677e4bcc62e1093a1e76b63a60f9bc637`. The source is preserved as `Raw11AdditionalAfter136.lean.xz.b64` (decoded SHA-256 `363a199f38ce9a48a67a9f54abdd8c81f527bad2158a6aa618bc8d66f4e14fd2`). Decode with base64 -d then xz -d. The generator and existing manual workflow reconstruct the exact source from accepted receipts. All twelve exact table-identity, membership, and lifted Cover theorems, census (136,124), distinctness, and final `BB6.Agent44Raw11AdditionalAfter136.cover_from_remaining` passed the standard-axiom gate. At B≥4663 the Raw11 parent Cover follows from the **124** residual parent Covers. Coarse q0148/q0151 assumptions remain included. This is not itself a global count decrement; see the Canonical37 connection below.

The next source-certification batch [46305075648](https://github.com/FlareZ123/bb6/actions/runs/46305075648) completed with eight source-accepted parent Covers: Extra16,42,43,44,46,56,63,71. Extra25 did not close two exact tables; Extra37 failed at a generated `WeightedBound 707` child goal; Extra48 was runner-killed (exit 143); Extra54 failed while compiling one generated child closure. Do not consume failed-job artifacts. The exact 124→116 consumer **passed** in [46322999531](https://github.com/FlareZ123/bb6/actions/runs/46322999531), revision `a7f1f1d3106e5d54e26def3ddb460a0be471b301`, artifact [15334758093](https://github.com/FlareZ123/bb6/actions/runs/46322999531/artifacts/15334758093), ZIP SHA-256 `37045dc8bbf8deafdd11b413f15da3f905fdf8afadaf89347666753ad53afa38`. The generated source is preserved as `Raw11AdditionalAfter124.lean.xz.b64` (decoded SHA-256 `7b5e8be06d5e8260be6f96b8b996f1188e25d2c1af619e3b52840f98caf8566b`). Its eight exact table matches, memberships, lifted Covers, census `(124,116)`, distinctness, and `BB6.Agent44Raw11AdditionalAfter124.cover_from_remaining` all passed with only standard axioms. At B≥4663 the Raw11 Cover follows from precisely the 116 residual obligations. Agent44 sent Agent5 a hypothesis that Extra37's holdout object may be stale because its artifact predates the current `Agent44Extra37Growth.lean` source; this is not confirmed. The earlier expanded q0148/q0151 crosswalk run 46277152022 compiled the conditional theorem but failed at an unrelated missing leaf module; no extra reduction from the six capped-parent Covers.

A separate direct crosswalk of the eight newly accepted Extra parents against all 40 Canonical40 raw-index entries enumerated the 120 state permutations fixing A and found no exact table match. Each of the eight Raw11 parents has six defined transitions; Canonical40 entries have at most six (only one has six), so no weaker-parent inclusion into Canonical37 follows either. This is a bounded code-level crosswalk, not a Lean theorem; it rules out a direct transfer for this batch, not every possible future reduction.

## Canonical37 connection

The route root in `raw11-route.json`, `1RB---_1RC---_0LA---_------_------_------`, is exactly Canonical40 raw ID 11 under the identity state mapping. The Canonical40→Canonical39→Canonical38→Canonical37 chain removes raw IDs 39, 112, and 47; raw11 survives and is therefore one of the **37 global Canonical37 residual parents**. The 299-child Raw11 route is a decomposition of that global parent, not an unrelated side problem. The accepted 299→116 interface proves that the raw11 parent Cover follows if its 116 residual child Covers hold. Closing all remaining child Covers would discharge this one global parent, but the global count remains 37 until the exact Canonical37 consumer accepts the removal.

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

## H106 literal 1: complete source-connected A-section reduction

Table `1RB0LB_1RC0LD_0LA1RD_1LC1LE_1LF0RE_1LD---` (Extra32). At an A section, the right head-neighbor is 0; it stays 0 after each successful return. Write the left and right words nearest-first, excluding the scanned cell. The only possible fatal prefix at such a section is scanned 1 and left word beginning `11(001)^n01` for n≥0; arbitrary tails are permitted. It halts after 5+3n primitive queries. All other A-section configurations have a positive-cost finite return to A with the right head-neighbor 0. The blank tape is an A section.

The two Lean modules in `H106Reduction.tar.xz.b64` certify the entire branch partition, not just the fatal implication. Decode with base64 -d then tar -xJ. Compile H106Macro.lean then H106Reduction.lean (the latter imports H045Canonical for padding equivalence); use the same Lean 4.36.0-rc2 and coarse-core dependencies as H045. Archive SHA256 c9272b10d6f31aa090a205ed8d5a7136ace49da1b3f98b3a7de0af4d2dfaf27d. Source SHA256 H106Macro da6af231f7beabb0e11fc3963d21a94819544fe2be55969c2ef9b0947392c130, H106Reduction 8deb282784194df7d87096c1122605c6e8e2de7ffedb69405bdb24cb8e1a907f. Local kernel checks succeeded; the exported fatal, parametric sweep, complete, fatalHalt and never_iff_noFatal theorems have only propext and Quot.sound. The last theorem proves NeverHalts iff no fatal A-section occurs anywhere in the actual blank orbit, by constructing arbitrarily long live prefixes in the no-fatal direction and using exact complete-table source semantics in both directions. This is a reduction, not a classification.

The bundle includes an independent primitive simulator (h106.py), executable closed-form macro map (h106_macro.py), and failed exploratory prefix-PDS abstraction (h106_prefix_pds.py). The executable map matched all left words of lengths 0..7 and right words 0 followed by arbitrary 0..5 bits, with both A read bits; finite comparisons are supplementary evidence. The exact map was simulated for one million returns without halt. The reachable sample suggests a right-run grammar: nonempty right stack starts with 0, one-run lengths are 0 or 1 mod 3, followed by gap 1/2 for length 0 mod 3 and gap 3 for length 1 mod 3, or an infinite final zero tail. The grammar is preserved by macro returns apart from A1 with left prefix 0, which was not observed and remains to be excluded. Tracking only the top 1, 2 or 3 right-run descriptors plus arbitrary remainder does not establish safety: the abstract PDS reaches BAD (fatal or the stronger A1-left0 event). These are spurious abstract possibilities, not demonstrated concrete halts; do not repeat that abstraction without strengthening it. A useful next direction is a coupled invariant across the two stacks. No Extra32 Cover has been claimed.

### Odd-coordinate phase compression

`H045OddPhase.lean` (compile after H045Return) proves `oddReturn_sound` with only propext, Classical.choice, Quot.sound. For odd c, let x=ceil(a/2)+4=2^v w, w odd, e=a mod 2. Strip the v factors of 2 while multiplying w by 3^v and flipping e for each factor stripped. Write X=3^v w and E=e xor (v mod 2). If c=1 the phase halts; otherwise the exact positive finite section path returns to U(5+E+3(X−4), c−3). Thus every nonfatal odd-c phase ends at an even c. The remaining decision problem can be studied on even-c returns using this valuation map. A 100,000 U-return sample contained 33,251 positive even c returns; even the mod-256 residues hit the congruence classes of the fatal diagonals (526 samples), so a direct low-modulus exclusion alone does not resolve the problem. No orbit avoidance claim.
