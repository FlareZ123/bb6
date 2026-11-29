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
| 1RF | 46230430795 | see run receipt |

## Exact unbounded growth and grammar proofs

* E0=0RC: `Raw54ZeroLAGrowth.lean` proves all compatible completions never halt. After 7 steps the zipper is A with empty left stack and right stack 00 followed by two ones. S(k) returns to S(k+2) in 4k+7 primitive moves. All 25^5 physical completions are covered.
* E0=0LC, exceptional one-hole table `1RB---_1RC0RB_0RD0RF_1LD0LE_0LC0LA_1RA0RC`: `Raw54ZeroLAZeroLCGrowth.lean` proves a doubling return for arbitrary tail and positive even block of ones. The initial configuration at step 24 is A / 010101 / 11. Every macro doubles the right block and preserves the left marker and accumulated tail.
* E0=1LF: `Raw54ZeroLAOneLFGrowth.lean` proves the exceptional F0-hole table never halts; full branch source run [46233410164](https://github.com/FlareZ123/bb6/actions/runs/46233410164) succeeded; its receipt has not yet been joined into the parent.
* E0=1RB, `1RB0LF_1RC---_0RD0RC_1LD0LE_1RB0LA_---0LE`: `Raw54ZeroLAOneRBBinary.lean` and `Raw54ZeroLAOneRBClosure.lean` prove arbitrary-length blank-start live runs using a mutually inductive three-phase growth recurrence and finite padding. All 625 compatible literal completions are nonhalting.
* E0=1RB, `1RB0LF_1RC---_0RD0RC_1LD0LE_1RB0LA_0LB0LF`: `Raw54ZeroLAOneRBGrammar.lean` proves a seven-form closed configuration grammar. Left words have markers 0^(4g+2)1111; right words comprise 000011 and 0001^(4k+3) blocks, optionally terminated by 0001^(4k+5). A positive macro return consumes at most four outer padding zeros on each side. Arbitrarily padded blanks yield arbitrarily long live runs, hence all 25 completions never halt.
* E0=1RB, `1RB1LF_1RC0LD_0RD0RC_1LD0LE_1RB0LA_---1RB`: `Raw54ZeroLAOneRBTriple.lean` and `Raw54ZeroLAOneRBTripleClosure.lean` adapt the first binary-growth recurrence to a five-step triple-deletion rule. The 31-step padded seed and closure prove nonhalting of all 25 completions.

The three new 1RB leaf proofs compiled locally against original checker dependencies (artifact 15220979453), Lean 4.36.0-rc2. Their `never` axiom lists are propext and Quot.sound; `cover` adds Classical.choice. No sorryAx or native_decide. The cut generator imports all three at exact matching leaves. Full branch source gate [46237511132](https://github.com/FlareZ123/bb6/actions/runs/46237511132) failed at generation: three F1-hole residuals first reach their undefined query at 35,015, 34,879 and 35,015 live steps, beyond the 20,000-step discovery scan. `generate_late.py` generates balanced, 128-step zipper proof compositions for these exact tables, using `WeightedTNFCertificate.lastHole` and the canonical cut's bounded-leaf constructor at 100000. The first generated proof compiled locally with standard axioms only; full branch acceptance requires a fresh source gate.

## Shared pair-gap recurrence closes three of the six 0RA exceptional leaves

The same arbitrary-tail recurrence applies to three partial tables:

| Variant | Table | Live moves to common seed |
|---|---|---:|
| v0 | `1RB0LE_1RC1RA_0RD0RF_1LD0LE_0RA0LA_---1LA` | 638 |
| v1 | `1RB0LE_1RC1RA_0RD1RF_1LD0LE_0RA0LA_---1RA` | 634 |
| v3 | `1RB0LE_1RC1LC_0RD1RF_1LD0LE_0RA0LA_---1RA` | 702 |

Represent each right gap g by 0^g 11, and each left count k by (11)^k 0, nearest first. For the empty-left A-section with right gaps `[5,5] ++ [3]^m ++ [5,1,0] ++ R`, an exact positive path returns to the same family with m increased by two and R replaced by `[1,1] ++ R`. This holds for every natural m and arbitrary finite list R, not merely observed runs. The four phases are proved in [Raw54ZeroLAPairGaps.lean](Raw54ZeroLAPairGaps.lean); [Raw54ZeroLAPairSound.lean](Raw54ZeroLAPairSound.lean) lifts each gap edge to a positive sequence of actual TM moves via FAR.Represents, proves the blank seed, and derives NeverHalts and Cover for every compatible completion. Each proof handles all 25 physical completions of its one undefined transition. The three machine definitions are distinct.

Both files compiled locally with Lean 4.36.0-rc2 against the recovered original source dependency objects from artifact 15220979453. The exact checked blobs are cb6b04260fd68c1251d063c3c8accd262770f9a8 and 35e170fd7766132913d48fd5201e4bac4e45001f (commits 83fc0fbf and 9e78f7c8); growth, path_sound and never have only propext and Quot.sound; cover additionally has Classical.choice. No sorryAx or native_decide. The exact cut-generator integration is 27e26df6. In conjunction with the existing F1-hole binary-counter proof, four of the six hard 0RA tables now have local source-level closures. This is not yet the source-gated 0RA child Cover; two exceptional tables remain:

* `1RB0LE_1RC1RA_0RD1RF_1LD0LE_0RA0LA_---1RE`
* `1RB0RD_1RC1RF_0RD---_1LD0LE_0RA0LA_1LE1RA`

## Reproduction

The complete children are generated using `scan.cpp`, `far_scan.cpp`, `far_mut.cpp`, `periodic.py`, and `cutgen.py`. See `reproduce.sh` for the initial exact recipe and `prepare_branch.sh` for the extended branch generator. The independent prefix checker `ZeroLAPrefix.lean` proves equivalence to the original canonical cut checker; `ZeroLAConditional.lean` proves the generic residual implication. Search and generation code are untrusted. The first full scan at horizon 500 has 981577 nodes and 39369 residual leaves. Exact input bank and scan hashes are in `prepare_branch.sh`. The three initial child proofs use bound 1000 and the original uncompressed periodic certificates. To compile the parent, include generated cut directories and certificate directories on LEAN_PATH, together with the original source dependency closure.

Local dependency objects were obtained from artifacts 15220979453 and 15266719930. Original 169 DFA bank recovered from artifact 15257790728. Existing manual workflow `agent8-raw54-onerd-choice.yml` mode zeroLA handles full source branch recompilation; `agent43-raw54-zero-la-join.yml` combines accepted receipts. Source gate 46212976979 corrected a precompilation failure in 46211668344.

## Next obligations

Join the accepted 1LF receipt and finish the repaired 1RB source gate, then join accepted receipts, and close 0LF, 1RA, and 0RA (one, two and two still-open exceptional tables respectively after computational filters and the four local 0RA closures). The new scan, finite-automata search, and extended block-gram search have resolved many other candidates computationally; candidate counts are not accepted theorem coverage. Do not repeat the previously closed E1=1RD residual bank.
