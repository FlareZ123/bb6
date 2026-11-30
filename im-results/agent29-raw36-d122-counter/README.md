# D122 counter certificates

**Status (2026-11-30 06:22:13 UTC): the complete D122 parent Cover is now source accepted at weighted bound 42,175.** The exact 4,868-leaf union and all 57 registered nonhalting certificates passed the original-source Lean acceptance in [run 46363982710](https://github.com/FlareZ123/bb6/actions/runs/46363982710), artifact 15351962133 (3,387,452,604 bytes; ZIP SHA-256 c13c0bb1d0e27e4adaac8f1457b3636e7e81353660a0bae4d8a079b645cf8dc2). This closes D122 (Raw36 D1=1RE) only; the enclosing Raw36 parent and all 37 Canonical37 residual Covers remain open. The D122-to-Raw36 five-live source bridge is being retried in [run 46367128322](https://github.com/FlareZ123/bb6/actions/runs/46367128322). Initial run 46365726742 reached the accepted artifact but failed because the manifest omitted an optional `claim.conditional` field; the reader now treats that absent metadata field as false (commit 7d6c070). The academically scoped result is [indexed here](../../results/2026-11-30-raw36-d122-full-parent-cover-agent29.md).

The D1=1RE parent is `1RB---_1RC---_0RD---_0LD1RE_------_------`. Its authenticated scout census (run 46122807180, artifact 15254597601, ZIP SHA256 dc9b58c67c17f8531d73a770748995a92e203f2710c5d0e1ce1f0e5f328563f4) contains 5,085,721 tree nodes and 4,868 OPEN literal tables. Recent transfer [run 46254164056](https://github.com/FlareZ123/bb6/actions/runs/46254164056), artifact 15308242061 (ZIP SHA256 a868b0b75d1fe58ab342c71560b30660ad05f0eb2bdb24a5e5b86aa086a9ef8b), finds 2,345 FAR and 2,336 structured candidates and leaves exactly 187 keys. These are candidate certificates, not a source-accepted parent Cover. The triangular counter is in that exact remaining.txt; the triple counter is already in the covered portion. Residual solver [run 46261632364](https://github.com/FlareZ123/bb6/actions/runs/46261632364), artifact 15310797834, ZIP SHA256 aabf312799e876fb425c88b869130d92ea2077af18d7eb81cf22965edb4b10dc, found 130 candidates (9 late-hole, 89 periodic-transfer, 20 adaptive-suffix, 12 opaque-pump); 57 keys remain. The job deliberately exited 1 because the remaining set is nonempty; artifact uploaded successfully. Six new source-certified counters are in those 57; five overlap its candidate bank. Including the twenty-one additional checked proofs below, the registered exact union then left 30 keys; do not subtract overlapping proofs again. At the time this candidate union was assembled, its rows still required source acceptance; the complete 4,868-leaf union and 57-row residual bank are now accepted by run 46363982710.

## Final three residuals: common recursive transducer

The three exact residuals listed in [remaining-4.json](remaining-4.json) other than E1RF are discharged by Agent7's source-accepted [TrioMacroSound.lean](TrioMacroSound.lean), [run 46328767011](https://github.com/FlareZ123/bb6/actions/runs/46328767011), source 01157cd3aee9e541b9d70b9b3275c588fed6b26f, closure artifact 15337496725 (sha256 c10663d13526bfb958db4684d388a140293849d426713c772f030985567b0dea). All three exact literal tables and never theorems are registered. The common [paper proof](TrioRecursiveTransducerProof.md) is supported independently by Agent29's kernel-checked [TrioWindows.lean](TrioWindows.lean), [TrioSemantics.lean](TrioSemantics.lean), and [TrioRoot.lean](TrioRoot.lean), commit 715f6122395462491a895d48770d773ae1da8d48: 48 arbitrary-context finite primitive windows, exact H/K semantics, and positive-cost two-return root map with exact cost. The independent root proof conditions only on transducer orbit closure. Use the already accepted Agent7 certificate for the parent bank, not the conditional alternative.

The final bank has 57 distinct exact keys, with no residuals left over. The preceding E1RF proof was accepted by Agent18 in run 46322639005. The census and residual artifact exact-union verification and generated source Cover gate both passed in run 46363982710.

## Triangular counter: new exact source theorem

Literal `1RB1LA_1RC0LE_0RD---_0LD1RE_0LA1RF_1RD0RB`. All 25 C1 completions never halt. The checked source is [Raw36D122Triangular.lean](../agent29-raw36/Raw36D122Triangular.lean) (commit 9b5db3a57a00903e3dac77fd120e0aa5b011e247), namespace BB6.Agent29D122Triangular. Put U(k)=1^k and use original Z0 lists with the current cell at the left list head. For a,b≥0 define

- X(a,b) = (C, 010 U(4a+4), U(4b) 0).
- Y(a,b) = (C, 010 U(4a+4), U(4b+1) 00).

Exact blank entry: X(0,0) at step 54. Uniform finite arbitrary-tail transition reduction gives X(a,b+1)→X(a+1,b) and Y(a,b+1)→Y(a+1,b), each in 26 steps. The two boundary rules are X(a,0)→Y(0,a) in 40+4a steps and Y(a,0)→X(0,a+1) in 54+4a steps. Their proofs split at the A1 leftward unary scan (4a+6 and 4a+9 moves respectively), then apply the same fixed 21-step tail rule. Induction on b composes the transfer rules.

Consequently X(n,0)→X(n+1,0) in exactly 120+60n steps. The checked epoch_time theorem gives exact blank-root return time 54+90n+30n² for every n. The never theorem uses the original raw-machine bridge never_of_growth and arbitrary positive-cost epochs; no finite simulation bound or assumption about C1 is used.

## Four-cell binary counter family

[Raw36D122FourCounter.lean](../agent29-raw36/Raw36D122FourCounter.lean), commit ce89646e3c0fb37c71ec0d65e3282947bf195bc1 (blob ef0cd6bcaf6fa5cbf4d11a9057fe3fb8ad4dd274), proves universal nonhalting for four literal partial tables:

| Variant | Literal | Entry | Increment cost |
|---|---|---:|---:|
| v0 | `1RB0LD_1RC1LA_0RD0RB_0LD1RE_1RF---_1LB0RF` | 82 | 64+8c |
| v1 | `1RB1LC_1RC0RB_0RD0LD_0LD1RE_1RF---_1LA0RF` | 82 | 64+8c |
| v2 | `1RB1LE_1RC0RB_0RD---_0LD1RE_1RF0LD_1LA0RF` | 82 | 64+8c |
| v3 | `1RB1LE_1RC1LD_0RD---_0LD1RE_1RF0RB_1LA0RF` | 102 | 80+8c |

Here c counts leading one bits (little-endian). Common C-section left 0101(0000)^k011 and right 0 followed by four-cell digits. F sweeps carry blocks, D sweeps reset blocks. Induction on digit list and arbitrary-tail four-zero sweep establish binary successor. These four tables and the triangular counter overlap the 130 residual-search candidates; do not subtract again.

## Base-four counter families (six genuine remaining misses)

[Raw36D122BaseFour.lean](../agent29-raw36/Raw36D122BaseFour.lean), commit c1fc919c83156aa3fc6d441e4ba903bfed047061, blob 2dce3355e630ec9b4e6ccff7427764c081a48641, proves `1RB1LD_1RC0RB_0RD---_0LD1RE_1LA0RF_1LE0RF` never halts for all C1 completions. A0 left 01, right 11 followed by base-four encoding, entry step 33. Blocks 00000, 11000, 00110, 11111 encode digits 0..3; terminal 1 shortened to 110. B1 erases leading digit-3 blocks, D0 restores zeros, exact branch increments first non-3. Each carry adds 10 steps. Base costs 20, 24, 24 for nonterminal 0,1,2; terminal 3 overflow 30.

[Raw36D122BaseFourVariants.lean](../agent29-raw36/Raw36D122BaseFourVariants.lean), commit cc069dc582059d7de3c6bcd04ca608dcc6e213ee, blob 6f8e9364c3765f3b0d9c9a9348a3a3b802a80abb, proves five further tables with prefix `1RB1LD_1RC0RB_0RD---_0LD1RE_1LA0RF_`:

| Variant | F transitions | Digit width | Digit-2 cost |
|---|---|---:|---:|
| lc | 1LC1LA | 6 | 26 |
| ld | 1LD1LA | 5 | 22 |
| le | 1LE1LA | 5 | 20 |
| rd | 1RD1LA | 6 | 26 |
| re | 1RE1LA | 6 | 24 |

A0 right 1 followed by encoding, blank entry step 27. Width-w blocks 0^w, 11 0^(w-2), 0011 0^(w-4), 1^w; terminal 1 and 2 shortened to 110 and 00110. Costs 16 for digit 0, 20 for digit 1, listed cost for digit 2, plus 2w per carry; terminal 3 overflow 16+2w. All six base-four tables are in the exact 57-key residual after CI candidate search; all six have source-checked universal C1 nonhalting.

## E-root variable counter (two genuine misses)

[Raw36D122EVariable.lean](../agent29-raw36/Raw36D122EVariable.lean), commit `6ad80125334e8c975d021961ffab9871caf65765`, blob `170ba41cd87332eb7b9d92b48a7565e02df1e0fe`, proves both tables `1RB1LD_1RC0RB_0RD---_0LD1RE_1LA1RF_0LB0RB` and `1RB1LD_1RC0RB_0RD---_0LD1RE_1LA1RF_0LF0RB` never halt for all C1 completions. The common two-phase counter reaches its E-root at step 20, uses finite carry rules followed by an inductive arbitrary-tail reset, and returns to the alternate phase for every finite digit list. The two tables differ in F0, which is handled in the uniform proof. Both namespaces are registered in the manual-extra bank.

## Octal counter (one genuine miss)

[Raw36D122Octal.lean](Raw36D122Octal.lean), commit `575b9d079bc7e9631248627b8ddd9435b5cf315d`, blob `848320ae972dc85a8b4ee732bcb4e9e7b23b9fb5`, proves `1RB1LC_1RC---_0RD1RF_0LD1RE_1LA1RA_1RD0LA` never halts for all B1 completions. Blank entry is step 32, A-root left list `0110`, right list `0`. Eight low-digit codes are 000000, 010000, 000100, 010100, 000010, 010010, 000110, 010110, with shortened terminal digits. Each carry consumes six cells and pushes six ones onto the left in six steps; a three-step sweep per left one and fixed eight-step tail restore zeros. The step theorem inducts on the octal syntax, covering arbitrary carry depth and overflow. Its never theorem transports arbitrarily long exact partial runs to the original machine. Both new sources compiled with the pinned Lean and original dependency sources below, with exactly `[propext, Quot.sound]`.

## Two ternary counters (two genuine misses)

[Raw36D122Ternary.lean](Raw36D122Ternary.lean), commit 0684e7b5bfcce71bda8b77e20a59e05ccad7fd55, proves the literal `1RB1LD_1RC0LB_0RD---_0LD1RE_1LA1RF_0RB0RF`. Low digits are 0000, 0110, 1111; the four-step carry adds four zeros to the left and a D reset restores them. [Raw36D122TernarySeven.lean](Raw36D122TernarySeven.lean), commit 57d8bb3be4396ce2ee153b9cf20b47529d61be64, proves `1RB1LD_1RC0RF_0RD---_0LD1RE_1LA1RF_1LF0RB`. Digits are 0000000, 1100000, 0011000 with short terminal forms 110, 00110; the 27-step carry adds seven zeros. Both reach the E root at step six. Structural induction on digit lists gives arbitrary-depth carry and overflow.

## Unary-run record calculus (four genuine misses)

[Raw36D122RunRecords.lean](Raw36D122RunRecords.lean), commit 3b8191057f9a4eff3079671d1c06a01c3942ab67, blob f146875daba0dfcb071eb235339bbed2432343c9, handles four literal partial tables:

- `1RB0LF_1RC0LB_0RD---_0LD1RE_1LB0RF_1RA1RB`
- `1RB1LE_1RC0LB_0RD---_0LD1RE_1LB0RF_1RA0LA`
- `1RB1RC_1RC0LB_0RD---_0LD1RE_1LB0RF_1RA---`
- `1RB1RC_1RC0LB_0RD---_0LD1RE_1LF0RF_1RA0LB`

Use E1 left words 110 U(a0) (010 U(ai))* with all runs at least two; right records rec(k)=0^k1 grouped as (1,k≥2) or (1,1,j≥1), terminating in an explicit zero. An exact left sweep decrements each unary run and emits rec(n+1); paired delimiter scans emit rec(1) before the record. Structural induction on left runs proves flush; the finite read rules handle normal, short and boundary cases and return to the same grammar. Entry is step 24. The closed and never theorems compile with [propext, Quot.sound]. This proves nonhalting for all compatible completions, even the two-hole third variant.

## Three extended unary-record families (eleven genuine misses)

[Raw36D122RunRecordsTwo.lean](Raw36D122RunRecordsTwo.lean), commit 0c1f709bd75a4219d2efef851105e1bff71e3ede, blob 23debb1badea514f2f4c4f8d632d2031479c1416: variants 6–9 of the authenticated 57-key residual. Nonfinal left runs have length ≥3. Right grammar has normal (1,k≥3), short (1,2,j≥1), terminal (1,1), and blank or single-zero boundary. F1 sweeps left. 

[Raw36D122RunRecordsThree.lean](Raw36D122RunRecordsThree.lean), commit 26a440be458761b6017bf37141a260a527775756, blob f26fc47145d8f8250ba192444713ce5f650c0299: variants 4,29,30,50,53. Nonfinal runs have length ≥4, normal (1,k≥4), short (1,3,j≥1), terminal (1,1). The left entry/read macro costs vary for V50; E1 branch costs vary for V30/V53. All close the same grammar and avoid C1 (and A1 in V4).

[Raw36D122RunRecordsFour.lean](Raw36D122RunRecordsFour.lean), commit 035e24e57f919a62e4502ea27a1a30c41e83eb39, blob 904b4d1d731381bb056c9c8225950cddd1ba48f8: variants 51,52. B1 sweeps left, nonfinal runs ≥4, normal (1,k≥4), short (1,3,j≥1), terminal (1,2). F1 never reached. Each source proves closed and never with [propext, Quot.sound]. These eleven certificates extend the preceding four-record family rather than rely on finite empirical growth.

## Leftward quaternary counter (one genuine miss)

[Raw36D122LeftQuad.lean](Raw36D122LeftQuad.lean), commit 2b9bfab46cd65468ab7b999585a7c45d66e8a59c, blob 0cf85115ee09d52e7e8e4eda7357958020cb87cf. Literal `1RB---_1RC1LF_0RD0RC_0LD1RE_0LF1LB_0LA1LE`. At A0, left list is 0 followed by low digits 000,100,011,111 (terminal 1 shortened to 1), right list fixed 0010000. Nine-step entry to B scan; B/F/E consumes a three-one carry in three steps. C1 sweeps right and restores the carried zero blocks. Positive return implements base-four successor by induction on the digit grammar. Blank entry at step 40. step_carry and never compiled with exactly [propext, Quot.sound].

## Stack and binary-record family (nine further genuine misses)

[Raw36D122ARecords.lean](Raw36D122ARecords.lean), commit 6933e4f600a6775e66cc45917a9523b863006951, blob 16a3ad3dec0118b41f0874c831c1fdd5b3bdb87a, proves all compatible completions of nine exact keys (indices 4–12 in remaining-25.json) never halt. With P=0010 and Q=1110, the C-section has left Q^k11111 and right 1 followed by little-endian digits 0^(w-1)b and terminator 00, where w is 5 or 4. Arbitrary-tail finite transition reductions implement binary carry, block scanning, stack flushing and promotion. Induction on the digit list and stack depth proves the positive-cost epoch (k,bits) → (k+2, increment(bits)) for k≥1. Blank entry is k=2 with empty digits; exact entry costs are 155,143,143,155,173,143,155,155,155 in local variant order. The closed and never theorems compile against the authenticated five original dependencies in Lean 4.36.0-rc2 with precisely [propext, Quot.sound]. The nine namespaces are registered in the manual bank. This is an unbounded all-completions proof, not a finite trace observation.

## Recursive exponential block growth (one further genuine miss)

[Raw36D122RecursiveGrowth.lean](Raw36D122RecursiveGrowth.lean), commit a1359acc5a16bc56a3a8ebd9dae276c63b0dd26d, blob 8dee631842c274c7e1fba273997a88415a0a1313, proves the literal 1RB1LE_1RC0RF_0RD0RA_0LD1RE_0LA1LA_---0RC nonhalting for every F0 completion. Let S(n)=(1110)^n000, R(n)=0 S(n), and h(0)=21, h(n+1)=3h(n)+22. The key arbitrary-tail identity is A(00abL,S(n)) → A(bL,a1R(n)) in exactly h(n) steps, for arbitrary bits a,b and tail L. The inductive case composes three calls of depth n and five finite transition reductions. Phase A([],11011 R(n)) grows to the next phase in 84+2h(n) steps, with blank entry at step 54. The recursive, epoch and never theorems compile in Lean 4.36.0-rc2 with exactly [propext, Quot.sound]. This is an all-depth exponential recurrence proved from original transitions.

## Variable-width unary-record family (three further genuine misses)

[Raw36D122VariableRecords.lean](Raw36D122VariableRecords.lean), commit 8d156cea646a4b8c45515a9c9c77ed43c5ab9f6d, blob d6a85c9d30d8582c65f82ebc36756698ef6bd53f. The three exact residual keys (local indices 3,22,23 in remaining-25.json) share E1 left words 110 U(a0) (0 U(d) 0 U(ai))* with terminal run ≥2 and nonterminal run ≥m, for (d,m)=(2,4),(1,6),(2,2). Right records rec(k)=0^k1 are grouped into normal (d,k≥m) and short (d,m−1,j≥1); terminal pairs (2,1) and (1,2) occur in the first two variants, followed by 0. The third uses the ordinary normal pair (2,2). Arbitrary-tail left scan and read-loop identities, inductive flush and the four-case closed theorem give a positive return for every word in the grammar, from a step-24 blank entry. The exact table previously labeled V56 is included without changing its transitions. Original-source Lean 4.36.0-rc2 compilation reports precisely [propext, Quot.sound] for closed and never. All compatible completions are nonhalting.

## Recursive gap-counter pair (two genuine misses)

[Raw36D122GapCounterPair.lean](Raw36D122GapCounterPair.lean), commit 9092a20818569c47f40437271e96052294e3a8ec, blob bdc695061a19eaf5e28fe5f5a0bc3d1feb76c80f, proves every compatible completion of `1RB---_1RC0RF_0RD0RA_0LD1RE_1LF1LB_1LB0LF` and `1RB---_1RC0RF_0RD0RA_0LD1RE_1LF1RF_1LB0LF` nonhalting. Agent7 independently supplied a paper proof in [A1RFNestedStack.md](A1RFNestedStack.md); this original-source formalization uses a different exact F-section. At step 63 the section has left 0 and right 0001 followed by a distinguished zero gap of length n+1, a 1, and a gap word. The closed grammar is [1], d::g for d≥3, or 2::c::g for c≥1. Its successor maps [1] to [3,1], d::g to 2::(d−2)::g, and 2::c::g to (c+3)::next(g). Arbitrary-tail transducer induction proves each epoch returns with n incremented and the successor gap word. Both exact never theorems and the transducer and epoch theorems compile using the five authenticated original-source dependencies in Lean 4.36.0-rc2, with exactly [propext, Quot.sound]. Source SHA256: 5e6cde23e42be02d09b572c36af2e76aa4339572aaaf28c32a0dc0ab2c6fb0b2. Both rows are registered in the manual bank.

## Registration of prior results

[Raw36D122EarlierAdapters.lean](Raw36D122EarlierAdapters.lean), commit 7ecab59a8ffdcb6024770d15c1741672942e9d7a, adapts five earlier source proofs (variable counter and four E-frame counters) to the semantic generator. These are registered but not independently recompiled in this invocation; their source acceptance would reduce the remaining count from 30 to 25. The earlier manual bank had 32 exact rows (27 locally checked, five earlier adapters awaiting full-bank source acceptance); the nine stack-record proofs increase that bank to 41, the recursive growth proof to 42, and the variable-width record proof to 45.

## Triple-cell binary counter (already in recent candidate bank)

Literal `1RB1LC_1RC1RF_0RD1LD_0LD1RE_0RF0RE_1LA---`; all 25 F1 completions never halt. [Raw36D122TripleCounter.lean](../agent29-raw36/Raw36D122TripleCounter.lean) compiles with the same original-source dependencies. The literal occurs in the exact D122 scout census but not in the 187-key recent residual; its proof is an optional independent semantic witness, not an additional candidate-bank decrement.

Write enc(xs) for the LSB-first list of bits with each bit repeated three times. In the original Z0 convention, let D(k,xs) have state D, left list (000)^k11, and right list enc(xs). E(k,xs) has state E, left list formed by prepending the head of enc(xs) (default 0) to the same left list, right list its tail. Blank entry is D(0,[1]) in 13 steps. The five exact rules are:

- D(0,xs) → E(0,xs), 1 step.
- E(k,1::xs) → E(k+1,xs), 3 steps.
- E(k,0::xs) → D(k,1::xs), 7 steps.
- E(k,[]) → D(k,[1]), 7 steps.
- D(k+1,xs) → D(k,0::xs), 3 steps.

Induction on k gives reset; induction on xs gives carry-return. Hence D(0,xs)→D(0,increment(xs)) in 8+6c steps where c counts the initial run of ones. Iteration avoids F1. The paper derivation gives return time 14·2^j−1 for numerical value 2^j (not separately formalized). Independent finite cross-check: node replay.cjs (18,907 cases plus entry).

## Original-source compiler evidence

Recompiled all five dependency sources extracted from accepted original-source artifact 15268397082 (ZIP SHA256 6a902934fd4a9632d76c45352a9d20934d021c9900c628e12dc2ef680079ff64), in this order: Frontier, Symmetry, RootShift, SparseZipper, SweepPumping. Lean 4.36.0-rc2, commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a, locally compiled all five counter sources. All never theorems, all counter_step theorems and the triangular epoch_time theorem report exactly [propext, Quot.sound]; no sorryAx or native_decide. Source SHA256 pins:

| File | SHA256 |
|---|---|
| Frontier.lean | 63f4c742baf26e8af60a36dc76600c799dd84ef46a1555703a80ba8bc651ee0d |
| Symmetry.lean | b363b3b4cf82a1ce76e4d62b7526beaf8c535b3dd908aa4977d05148e3ebcf3d |
| RootShift.lean | a02d57b8c9412ff09e7dbc7e62024e2c3a9bb8594b71486d2d4dc48227a0a76a |
| SparseZipper.lean | 46d74ebad141d7123d2921086becf7ce42658ae05f010f0862c579c103231b27 |
| SweepPumping.lean | 346daa8772700ee235c8342a1128153c43317dd1724e8f95b5e004e50fbd732f |
| Raw36D122TripleCounter.lean | b94b8523be2d5447e2d31ec5d897b59960f509275f5fdec56b7eced51b99eba7 |
| Raw36D122Triangular.lean | 5fdf263bf9cdb84c2970520468b7565c89328cb57d2f067f382d076bb759c79d |

A V56 extension attempt for `1RB0RE_1RC0LB_0RD1RF_0LD1RE_1LB0RF_1RA---` was withdrawn after run 46303163922 found `normal_pre` and `short_pre` proof failures (`sorryAx` downstream); see [the failure note](v56-extension-failure.md). The withdrawn proof is preserved as historical evidence; its literal is now discharged by the stronger variable-width grammar below. The full-bank audit dynamically imports every module in `manual-extra-d122.json` and prints each theorem's axiom profile. The complete 4,868-key parent gate is now source accepted in run 46363982710 at weighted bound 42,175. This closes only the D122 subcylinder, not Raw36 or a Canonical37 global residual; no global roster decrement is claimed. The existing semantic generator supports manual-extra rows; insert a theorem only if its key is otherwise missing, and prove definitional table equality at the original source gate.
