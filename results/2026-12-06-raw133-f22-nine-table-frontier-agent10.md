# Raw133 F22: unconditional five-hole Cover and exact residual reduction

**Accepted F22 boundary (7 December 2026): F22 is closed.** `BB6.Agent10Raw133Join6V18.f22_cover : Cover (WeightedBound 1000000) Agent10Raw133F22.parent` is source-accepted in [run 47699871724](https://github.com/FlareZ123/bb6/actions/runs/47699871724), revision `ce4443fa62dd0e97f92ac2f832c3d164e1e4abb7`. The same module's `six_hole_cover_of_remaining` at bound 2^280 requires exactly seven coarse five-hole Covers (F03, F09, F14, F15, F16, F17, F20) and no F22 fine premise; the checked cylinder size sum is 68,359,375. This closes the F22 child, not the six-hole parent, Raw133, or the global Canonical35 frontier. [Accepted source](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133Join6V18.lean); [compiled receiving artifact 16009091582](https://github.com/FlareZ123/bb6/actions/runs/47699871724/artifacts/16009091582), SHA-256 `bde6b273d2590229c39746bfa60ad89eeeb296dea21dda61b33b4c5780b031cb`.

**Final F22 leaf:** P110 `1RB0LF1RC0RB0RD0RF1LE0RD0LA---1LA1RE` has the unconditional all-completion nonhalting theorem `BB6.Agent10F22P110Cycle.cover (B : Nat)` in [F22P110CycleProof.lean](../im-results/agent30-raw133-0la-neighbor/F22P110CycleProof.lean), source-accepted [run 47699519653](https://github.com/FlareZ123/bb6/actions/runs/47699519653), revision `4edc1b0c5bda7ecd5ca7317fccdf8082a2fa9c22`. Its guarded 289-return prefix reaches the translated cycle; each traversal preserves the fixed core and adds 228 outer `101` blocks for arbitrary initial block count. The compiled closure artifact 16008532370 (SHA-256 `11f3adbc30315e582c1f55747bd36a383287d8f3d5f23de778af89c5ba52915a`) is pinned by [V18](../im-results/agent30-raw133-0la-neighbor/join6-v18-pins.json). The V18 receiver checks source hashes, exact table identity, reuse of V17 and P110 roots, and named theorem axiom profiles. The accepted lineage was restored in `b9a9f3b7` after a duplicate rewrite; do not re-solve P110 or use the cancelled duplicate run 47738469604.

**Receiving boundary V19 (7 December):** [V19 source](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133Join6V19.lean) consumes the independently source-accepted [F03 parent Cover](2026-12-07-raw133-f03-universal-parser-agent30.md) into V18. [Run 47757168282](https://github.com/FlareZ123/bb6/actions/runs/47757168282) accepted revision `66ea22f924e89e5099a571c80096542eaa973649`, artifact `16033495121`, SHA-256 `53da66970060b04f49abe3a611a6208f45eba1d73daee8d2eb081791e5cb1433`. Its `six_hole_cover_of_remaining` at bound 2^280 requires precisely F09/F14/F15/F16/F17/F20, all coarse five-hole Covers; the checked cylinder sum is 58,593,750. This removes one coarse cylinder of size 9,765,625 from V18's obligation. It is not a global frontier decrement.

**Current receiving boundary V20:** [F09 counter Cover and exact integration](2026-12-07-raw133-f09-counter-cover-agent10.md) closes F09 and leaves five coarse five-hole premises at 2^280, checked mass 48,828,125 (run 47761262463, artifact 16035400187). The following sections preserve the mathematical development and historical V11–V19 receiving boundaries.

**Theorem (6 December 2026).** For the six-hole Raw133 cylinder
`P = 1RB0LF_1RC---_0RD---_1LE---_0LA---_------`,
the kernel-accepted `BB6.Agent10Raw133Join6V11.six_hole_cover_of_remaining`
at weighted bound 2^280 requires exactly eight five-hole receiving literals:
F1 indices 03,09,14,15,16,17,20,22 (in write/direction/state order).
The direct cut mass is 8*25^5 = 78,125,000. V11 consumes the unconditional
F08, F10 and F19 Covers at 10^6 and the previously checked Covers.
Relative to the 11-branch V10 source this is three fewer branches; relative
to the strongest prior 10-branch receiving cut this is two fewer.
No decrement of the global Canonical37 root roster follows yet.

**F22 refinement.** Let P22 be P with F1=1RE. The discovery roster of 142
residual partial tables is reduced to 26 by a new exact conditional
parent theorem, and to **nine** by
`BB6.Agent10Raw133F22V2.cover_of_remaining`.
The conclusion is `Cover (WeightedBound 1000000) P22`, conditional only
on the nine literal Covers at that same bound. The 24 child checks, table
partition in both directions, and all 17 discharged literal Covers are
checked in Lean. In particular this is a source-consumed refinement, not
just a list of independently solved machines. The underlying index roster
is zero-based in the frozen F22 discovery artifact.

## New unbounded nonhalting proofs

In each case `cover (B : Nat)` holds for arbitrary B. Every compatible
completion is nonhalting: the proof uses exact arbitrary-tail macro
equalities and structural induction, not simulation to a finite cutoff.

* Index 132, `1RB0LF1RC---0RD0RB1LE1RA0LA0RE1LE1RE`.
  Let C(n,U) denote the A configuration at the left of the inclusive
  right word 101(000111)^n U, with blank left tail, U=00011, V=0001101.
  Step 59 reaches C(0,U). The exact advances are C(n,U) -> C(n+1,V)
  in 96n+155 steps and C(n,V) -> C(n+1,U) in 96n+147 steps.
  The two alternating sweeps have strictly positive clocks and cover
  all n; their induction is over the number of six-bit blocks.
  [F22P132GrowthProof.lean](../im-results/agent30-raw133-0la-neighbor/F22P132GrowthProof.lean),
  [accepted run 47650619874](https://github.com/FlareZ123/bb6/actions/runs/47650619874).
* Index 58, `1RB0LF1RC0RA0RD0RE1LE0LF0LA---1LA1RE`.
  At the A/zero section the right stack has a growing (10)^n prefix and
  an overlapping ternary counter. The encoded tail is `code false ds`,
  with digit carry rewrites d0=00v, d1=001v.tail, d2=01v (v has a leading
  zero). For arbitrary n and digit list ds the exact section transformation
  is (n,ds) -> (n+1,inc ds). Arbitrary-length carry push/pop costs 4/6;
  zero and one increments cost 8. This jointly proves prefix growth and
  counter progress without assuming a fixed finite tape size.
  [F22P58GrowthProof.lean](../im-results/agent30-raw133-0la-neighbor/F22P58GrowthProof.lean),
  [accepted run 47651887081](https://github.com/FlareZ123/bb6/actions/runs/47651887081).
* Index 97, `1RB0LF1RC0RA0RD1RA1LE1RE0LA---1LA1RE`.
  The same independent prefix grows by one block, with ternary digits
  encoded by disjoint 000,001,010 cells (`code true ds`).
  Carry push/pop costs 3/9; zero/one increments 8/10.
  The same (n,ds) -> (n+1,inc ds) all-length proof applies.
  [F22P97GrowthProof.lean](../im-results/agent30-raw133-0la-neighbor/F22P97GrowthProof.lean),
  [accepted run 47652108152](https://github.com/FlareZ123/bb6/actions/runs/47652108152).
* Indices 67 and 114: independently accepted finite abstract
  reachability (FAR) certificates using modulo-block and block-RLE
  descriptors respectively. Exact replay generator
  [replay_f22_hard.cjs](../im-results/agent30-raw133-0la-neighbor/replay_f22_hard.cjs);
  successful individual leaf jobs 146088169596 and 146088169621 in
  [run 47651435218](https://github.com/FlareZ123/bb6/actions/runs/47651435218).
  Other jobs in that run were not accepted; only these two were received.

The prior twelve accepted counter proofs are consumed from
F22TernaryCarryProof, F22TwoBitCounterProof, F22FiveBitCounterProof and
F22ShiftedTernaryProof. All source theorem audits allow only
propext, Classical.choice and Quot.sound.

## Reproducible source receiving proofs

| Exact theorem | Accepted run | Artifact / digest |
|---|---|---|
| [V11](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133Join6V11.lean) | [47649225938](https://github.com/FlareZ123/bb6/actions/runs/47649225938) | 15987856534 / 18dd6a9813c22cd79ff993295a6f21483d53872dbc0763d628bf0e0cc8507da1 |
| [F22 conditional parent](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133F22.lean) | [47653136741](https://github.com/FlareZ123/bb6/actions/runs/47653136741) | 15989131915 / 19eb79723dfd3c46f295b9f79a382dfde2771ff5ced5a36e68f0f272f047a325 |
| [F22 V2](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133F22V2.lean) | [47653498725](https://github.com/FlareZ123/bb6/actions/runs/47653498725) | 15988998223 / 8cb62672a2936182bd1a40f5614e3321e126516e33f50468483ba11d2baa8e4c |

The original F22 bank run 47649872762 accepted 23 of 24 child
receivers. Its single X03/015 bank was interrupted twice.
[The recovery script](../im-results/agent30-raw133-0la-neighbor/f22_recover_ci.py) substitutes a smaller
phase-block quotient for that exact bank, rechecks just that bank and
its child, and receives all 24 into the parent. It authenticates
each accepted predecessor job and artifact digest. The V2 receiving
script consumes the exact source-and-object closures of that parent and
the seventeen Cover theorems; it does not rerun discovery.
[Pin manifest](../im-results/agent30-raw133-0la-neighbor/f22-v2-pins.json).

**Historical V2 remaining:** F22 roster indices 5,6,66,75,87,110,111,113,131,
with exact literal rows in the V2 source. No claim that these nine
nonhalt or halt; no claim that F22 is unconditional. The original
one-hole index roster and the frozen descriptor inputs are discovery
artifacts, while the formal theorem depends on exact checked tables.

## Mixed-depth receiving theorem and further macro certificates

**V12 accepted:** [source](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133Join6V12.lean), [run 47654146307](https://github.com/FlareZ123/bb6/actions/runs/47654146307), artifact 15989866578 (SHA256 7082a0eba812909bd52967c44ad79981444075b7e72413b2c8c98bf63d963986). The exact F22 identity is checked, and the six-hole Cover at 2^280 follows from seven coarse five-hole Covers at 2^280 and nine fine one-hole Covers at 10^6. The kernel checks the exact hole count and sum of labelled cylinder sizes 7*25^5+9*25=68,359,600. This sum is a local upper bound on the size of the listed cylinders, not an independently proven cardinality of a global set or a Canonical37 decrement.

**Two more all-completions nonhalting Covers accepted:** F22 P5 and P6, [run 47654491170](https://github.com/FlareZ123/bb6/actions/runs/47654491170). Both use a 238-state joint-tape automaton and 82 exact A-return prefix cases. Instead of repeated linear pair-list scans, [CorrelatedIndexedCore.lean](../im-results/agent30-raw133-0la-neighbor/CorrelatedIndexedCore.lean) proves the same goodOK obligation from sparse per-source-state rows, and the same macroOK obligation by checking a finite list covering all prefix states. [split_macro_certificate.cjs](../im-results/agent30-raw133-0la-neighbor/split_macro_certificate.cjs) splits concrete kernel work into four-rule modules and kernel checks their exact flattening against the macro tree leaves. This replaces two interrupted monolithic attempts without changing the DFA or its semantics. The two exact Cover roots are BB6.Agent10F22Hard5.cover and BB6.Agent10F22Hard6.cover. The source consumer V13 at 50bb34bc1f2939b88cf569d6a1eb5f9247eeaf9f was dispatched as run 47654890692; pending at this checkpoint, so the accepted V12 theorem above remains the strongest accepted receiving result until V13 succeeds. V13 candidate leaves seven coarse and seven fine tables, size sum 68,359,550.

For the remaining P131, an exact arbitrary-length binary decrement macro is locally kernel accepted: [F22P131Countdown.lean](../im-results/agent30-raw133-0la-neighbor/F22P131Countdown.lean). See [handoff](../im-results/agent30-raw133-0la-neighbor/F22P131-countdown-handoff.md) for the conjectural guarded full-sweep recurrence. This is not a full nonhalting proof.

## Historical V17 successor: one F22 fine obligation (6 December, 19:12 UTC)

**Accepted V17:** [source](../im-results/agent30-raw133-0la-neighbor/Agent10Raw133Join6V17.lean), [CI 47688927280](https://github.com/FlareZ123/bb6/actions/runs/47688927280), commit ad97e3d9685b54d631e8d458f37b4f944664d313. V15 had four remaining fine literals. V16 incorporated P75 from the previous incarnation (accepted run 47687502452). V17 incorporates two new unconditional all-completion nonhalting Covers, the exact literals:

* P111: `1RB0LF1RC0RB0RD0RF1LE1LF0LA---1LA1RE`. [Proof](../im-results/agent30-raw133-0la-neighbor/F22P111WordMachine.lean), [independent acceptance 47688524233](https://github.com/FlareZ123/bb6/actions/runs/47688524233). The exact call/return macro interpreter uses ten frame types and call prefixes of at most seven bits. The forward-saturated certificate keeps the right word exact via finite automaton recognition, while abstracting the recursive frame stack into 21 descriptors.
* P113: `1RB0LF1RC0RB0RD0RF1LE1RB0LA---1LA1RE`. [Proof](../im-results/agent30-raw133-0la-neighbor/F22P113WordMachine.lean), [independent acceptance 47688238371](https://github.com/FlareZ123/bb6/actions/runs/47688238371). The corresponding certificate uses 180 descriptors, 360 active controls, 1,841 rows and 5,595 edges including terminal edges. The finite checker was independently accepted in run 47687873699. The generator is untrusted search; Lean proves the macro and certificate soundness and checks the concrete finite data.

Both conclusions are `cover (B : Nat)`, for arbitrary weighted bound. V17 `f22_cover_of_remaining` reduces the F22 parent at 10^6 to the single P110 literal `1RB0LF1RC0RB0RD0RF1LE0RD0LA---1LA1RE`; `six_hole_cover_of_remaining` reduces the six-hole cylinder at 2^280 to seven coarse five-hole Covers and this one fine Cover. Local size sum is 7*25^5+25 = 68,359,400. The global Canonical37 roster is unchanged; neither F22 nor Raw133 is closed.

**P110 precursor reductions (superseded by the accepted full proof above):** [macro core](../im-results/agent30-raw133-0la-neighbor/F22P110MacroCore.lean) and [handoff](../im-results/agent30-raw133-0la-neighbor/F22P110MacroCore.md). Arbitrary-length B/D scans and the 10n+3-step outer transport law are locally kernel-accepted. Finite word/frame abstractions still produce spurious bad paths; this is not a nonhalting proof.

**Correction:** the earlier finite bound 5,348 in F22P111LateQuery is for a different literal with D1=0RF, not P111. V16's initial exact-table check rejected the erroneous identity. The corrected V16, and V17 above, use exact matching literals; the misnamed finite proof is not counted among the residual discharges.
