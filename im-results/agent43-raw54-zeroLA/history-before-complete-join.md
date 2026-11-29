# Raw54, E1=0LA: proof and remaining frontier

Parent partial table: `1RB---_1RC---_0RD---_1LD0LE_---0LA_------`.
The next unassigned query is E0 at step 11. These five-hole cylinders are distinct from E1=1RD.

## Kernel-accepted parent reduction

`Raw54ZeroLAFirstJoin.lean` proves `root_reduction` and `conditional_bound` at weighted bound 100000. Initially eight of the 24 nonhalt E0 alternatives were discharged:

| E0 | Evidence |
|---|---|
| 0LD, 0RD, 0RE, 1LD | Direct translated cycles, checked in parent |
| 0RC | Exact unbounded growth theorem |
| 1RD | Complete disjoint cut (16921 tree nodes, 53 proof modules), bound 1000 |
| 0LE | Complete disjoint cut (13417 tree nodes, 42 modules), bound 1000 |
| 0LC | Complete disjoint cut (21697 tree nodes, 66 modules), bound 1000 |

The halt E0 alternative is included in the cut soundness theorem. Eleven additional children have been source accepted and joined in [46235151471](https://github.com/FlareZ123/bb6/actions/runs/46235151471). Thus five residual E0 cylinders remain in the checked parent reduction: **0RA, 1RA, 1RB, 0LF, 1LF**; the residual physical mass is 48828125 = 5 × 25^5. Earlier source join [46233438224](https://github.com/FlareZ123/bb6/actions/runs/46233438224) omitted 1RF and had six residuals. The accepted join is conditional, not a complete Cover of E1=0LA and not a global Canonical decrement.

## Independently source-accepted children

| E0 | Source-gated run | Artifact |
|---|---|---|
| 0LA | 46212976979 | 15290984485 |
| 0RB | 46212976979 | 15291361414 |
| 0RF | 46212976979 | 15291083900 |
| 1LA | 46212976979 | 15291497767 |
| 1LB | 46212976979 | 15292711456 |
| 1RE | 46212976979 | 15291288072 |
| 0LB | 46230430795 | 15298530114 |
| 1LC | 46230430795 | 15297104769 |
| 1RC | 46230430795 | 15297902557 |
| 1LE | 46230430795 | 15298277326 |
| 1RF | 46230430795 | 15299167382 |
| 1LF | 46233410164 | see run receipt |
| 1RB | 46244202033 | 15305030104 |

## Exact unbounded growth and grammar proofs

* E0=0RC: `Raw54ZeroLAGrowth.lean` proves all compatible completions never halt. After 7 steps the zipper is A with empty left stack and right stack 00 followed by two ones. S(k) returns to S(k+2) in 4k+7 primitive moves. All 25^5 physical completions are covered.
* E0=0LC, exceptional one-hole table `1RB---_1RC0RB_0RD0RF_1LD0LE_0LC0LA_1RA0RC`: `Raw54ZeroLAZeroLCGrowth.lean` proves a doubling return for arbitrary tail and positive even block of ones. The initial configuration at step 24 is A / 010101 / 11. Every macro doubles the right block and preserves the left marker and accumulated tail.
* E0=1LF: `Raw54ZeroLAOneLFGrowth.lean` proves the exceptional F0-hole table never halts; full branch source run [46233410164](https://github.com/FlareZ123/bb6/actions/runs/46233410164) succeeded; its receipt has not yet been joined into the parent.
* E0=1RB, `1RB0LF_1RC---_0RD0RC_1LD0LE_1RB0LA_---0LE`: `Raw54ZeroLAOneRBBinary.lean` and `Raw54ZeroLAOneRBClosure.lean` prove arbitrary-length blank-start live runs using a mutually inductive three-phase growth recurrence and finite padding. All 625 compatible literal completions are nonhalting.
* E0=1RB, `1RB0LF_1RC---_0RD0RC_1LD0LE_1RB0LA_0LB0LF`: `Raw54ZeroLAOneRBGrammar.lean` proves a seven-form closed configuration grammar. Left words have markers 0^(4g+2)1111; right words comprise 000011 and 0001^(4k+3) blocks, optionally terminated by 0001^(4k+5). A positive macro return consumes at most four outer padding zeros on each side. Arbitrarily padded blanks yield arbitrarily long live runs, hence all 25 completions never halt.
* E0=1RB, `1RB1LF_1RC0LD_0RD0RC_1LD0LE_1RB0LA_---1RB`: `Raw54ZeroLAOneRBTriple.lean` and `Raw54ZeroLAOneRBTripleClosure.lean` adapt the first binary-growth recurrence to a five-step triple-deletion rule. The 31-step padded seed and closure prove nonhalting of all 25 completions.

The three new 1RB leaf proofs compiled locally against original checker dependencies (artifact 15220979453), Lean 4.36.0-rc2. Their `never` axiom lists are propext and Quot.sound; `cover` adds Classical.choice. No sorryAx or native_decide. The cut generator imports all three at exact matching leaves. Full branch source gate [46237511132](https://github.com/FlareZ123/bb6/actions/runs/46237511132) failed at generation: three F1-hole residuals first reach their undefined query at 35,015, 34,879 and 35,015 live steps, beyond the 20,000-step discovery scan. `generate_late.py` generates balanced, 128-step zipper proof compositions for these exact tables, using `WeightedTNFCertificate.lastHole` and the canonical cut's bounded-leaf constructor at 100000. The first generated proof compiled locally with standard axioms only; the repaired full 1RB source gate [46244202033](https://github.com/FlareZ123/bb6/actions/runs/46244202033) subsequently succeeded.

## Shared pair-gap recurrence closes three of the six 0RA exceptional leaves

The same arbitrary-tail recurrence applies to three partial tables:

| Variant | Table | Live moves to common seed |
|---|---|---:|
| v0 | `1RB0LE_1RC1RA_0RD0RF_1LD0LE_0RA0LA_---1LA` | 638 |
| v1 | `1RB0LE_1RC1RA_0RD1RF_1LD0LE_0RA0LA_---1RA` | 634 |
| v3 | `1RB0LE_1RC1LC_0RD1RF_1LD0LE_0RA0LA_---1RA` | 702 |

Represent each right gap g by 0^g 11, and each left count k by (11)^k 0, nearest first. For the empty-left A-section with right gaps `[5,5] ++ [3]^m ++ [5,1,0] ++ R`, an exact positive path returns to the same family with m increased by two and R replaced by `[1,1] ++ R`. This holds for every natural m and arbitrary finite list R, not merely observed runs. The four phases are proved in [Raw54ZeroLAPairGaps.lean](Raw54ZeroLAPairGaps.lean); [Raw54ZeroLAPairSound.lean](Raw54ZeroLAPairSound.lean) lifts each gap edge to a positive sequence of actual TM moves via FAR.Represents, proves the blank seed, and derives NeverHalts and Cover for every compatible completion. Each proof handles all 25 physical completions of its one undefined transition. The three machine definitions are distinct.

Both files compiled locally with Lean 4.36.0-rc2 against the recovered original source dependency objects from artifact 15220979453. The exact checked blobs are cb6b04260fd68c1251d063c3c8accd262770f9a8 and 35e170fd7766132913d48fd5201e4bac4e45001f (commits 83fc0fbf and 9e78f7c8); growth, path_sound and never have only propext and Quot.sound; cover additionally has Classical.choice. No sorryAx or native_decide. The exact cut-generator integration is 27e26df6.

## All six hard 0RA leaves have exact local closures

Fourth pair variant `1RB0LE_1RC1RA_0RD1RF_1LD0LE_0RA0LA_---1RE`: empty-left A with right gaps `[5,5] ++ [3]^m ++ [5] ++ [7]^n ++ [3,1,5,1]` returns positively to (m+2,n+1). Blank reaches (0,1) after 784 live moves. [Raw54ZeroLAPair2Gaps.lean](Raw54ZeroLAPair2Gaps.lean) and [Raw54ZeroLAPair2Sound.lean](Raw54ZeroLAPair2Sound.lean) prove the recurrence and original-machine never/cover. Checked blobs 21d21179166e0d3a1c191dceb7874d84c383d657 and 3098e7f981670d1f2069d974c9d10371830737e5; commits b08e5de4 and 381a00c2.

Final C1-hole table `1RB0RD_1RC1RF_0RD---_1LD0LE_0RA0LA_1LE1RA`: A with left zipper [0], right word 011·0111111·(01111111111)^n·011 returns to n+1 in 207+120n live moves. Blank reaches n=0 in 89 steps. Two rounds of inductively iterated 15-step and 45-step transfers. [Raw54ZeroLAZeroRAC1.lean](Raw54ZeroLAZeroRAC1.lean) proves exact growth and compatible-machine never/cover; checked blob 1e4eb1826d9664f374b7790d719ec0a3c5e5165f, commit b8523532.

Both proofs use original dependency objects from artifact 15220979453, Lean 4.36.0-rc2. Growth/never axioms propext and Quot.sound; cover adds Classical.choice. Five new disjoint one-hole cylinders contain 125 physical tables. With the prior binary-counter leaf, all six hard 0RA exceptions now have exact local proofs. Integrated in 27e26df6, b185c347, 76a5719f. Full 0RA gate [46263682783](https://github.com/FlareZ123/bb6/actions/runs/46263682783) dispatched; not yet accepted.

The independently accepted 1LF and 1RB receipts were not joined: [46262301063](https://github.com/FlareZ123/bb6/actions/runs/46262301063) failed on shared module identity drift (Agent46CanonicalCut). Joiner cf5115c5 authenticates each manifest, prefers newer source on collisions, and recompiles incompatible objects through the existing checked dependency-closure cache. Fresh join dispatched; previous five-residual parent remains authoritative.

## Reproduction

The complete children are generated using `scan.cpp`, `far_scan.cpp`, `far_mut.cpp`, `periodic.py`, and `cutgen.py`. See `reproduce.sh` for the initial exact recipe and `prepare_branch.sh` for the extended branch generator. The independent prefix checker `ZeroLAPrefix.lean` proves equivalence to the original canonical cut checker; `ZeroLAConditional.lean` proves the generic residual implication. Search and generation code are untrusted. The first full scan at horizon 500 has 981577 nodes and 39369 residual leaves. Exact input bank and scan hashes are in `prepare_branch.sh`. The three initial child proofs use bound 1000 and the original uncompressed periodic certificates. To compile the parent, include generated cut directories and certificate directories on LEAN_PATH, together with the original source dependency closure.

Local dependency objects were obtained from artifacts 15220979453 and 15266719930. Original 169 DFA bank recovered from artifact 15257790728. Existing manual workflow `agent8-raw54-onerd-choice.yml` mode zeroLA handles full source branch recompilation; `agent43-raw54-zero-la-join.yml` combines accepted receipts. Source gate 46212976979 corrected a precompilation failure in 46211668344.

## Next obligations

Finish the refreshed join of accepted 1LF and 1RB receipts, await full 0RA gate, and solve the remaining hard 0LF and 1RA leaves (one and two). If 0RA is accepted, join its receipt too. The new scan, finite-automata search, and extended block-gram search have resolved many other candidates computationally; candidate counts are not accepted theorem coverage. Do not repeat the previously closed E1=1RD residual bank.


## 2026-11-29 carry-proof integration checkpoint

The two exact one-hole leaves in the E1=0LA / E0=1RA child now have quantified nonhalting proofs in `im-results/agent7-raw54-onera/Raw54OneRACarry.lean` and `Raw54OneRACover.lean`. The proof establishes the recursive base-four carry for arbitrary depth and lifts it through the original FAR table decoder. The exact B leaf is `1RB0LA1RC0RE0RD1RF1LD0LE1RA0LA---0LB` (the proof's code 23 is `1RF`; do not use `0RF`). The cut generator maps both leaves to these Covers. Source-gate run **46300689735** is still in progress.

The exact E1=0LA / E0=0LF one-hole leaf is `1RB0RC1RC---0RD1RA1LD0LE0LF0LA1RA0LC`. It was already proved by Agent7 in `im-results/agent7-raw54-zerolf/Raw54ZeroLFPump.lean` and `Raw54ZeroLFCover.lean`: the formal seed is 5,696 steps and the general growth epoch is `4792 + 240*k`. The proof's E0 code is 20 (write 0, move left, next F). I briefly added a duplicate with code 21 (move right), which was a different machine; both duplicate files have been deleted. Cutgen now imports `BB6.Agent7Raw54ZeroLF`. Run **46302548196** failed only because of the duplicate module source; corrected run **46302957263** is in progress.

The parent composer now preserves the three original bound-1000 child Covers (0LC, 0LE, 1RD) instead of dropping them. A join was dispatched with the 11 previously joined child artifacts plus the successful 0RA, 1LF, and 1RB receipts; run **46302681068** is queued. If accepted, this parent has exactly two remaining E0 cylinders, 1RA and 0LF. Once runs 46300689735 and 46302548196 succeed, rerun the join with those two artifacts to close E1=0LA completely. This reduces one of Raw54's residual E1 hypotheses; it does not by itself close the whole Raw54 root.
