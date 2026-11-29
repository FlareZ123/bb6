# Raw133 E0=0RD/D1=1RF — source-accepted hard leaf and complete-cut gate

**Status:** The formerly hard one-hole macro residual has an original-source Lean proof: [run 46310148778](https://github.com/FlareZ123/bb6/actions/runs/46310148778), source `7ff3521532d2fad198d1c03d64fad1de47ae0e76`, compiled artifact **15329259817** (SHA256 `c6057160661593e967f6074ec24c8609c0544277c725f6181a7c45c914e16d99`), standalone artifact **15329399298**. `BB6Generated.Raw133OneRf.safe` is `∀ m, compatible sourceTable m → WeightedBound 2000 m`, with standard Lean axioms only. The complete child proof is not yet accepted; its existing compressed-bank source gate is [run 46320474788](https://github.com/FlareZ123/bb6/actions/runs/46320474788), pinned to `4875e1c37cd386e53571c14b38d35f7cdce49d48`. The 37 global obligations are unchanged.

Exact parent: `1RB---1RC---0RD---1LE1RF0RD---------`; first F0 query at step 6, TNF support 6, 6 holes. Physical mass 25^6 = 244,140,625. At horizon 1000 the independent full-depth side scanner left 14,822 cylinders, mass 1,728,350. Late-state closure and standard FAR classified 14,793, extended RLE 26, leaving three. Two exact residuals first query C1 at steps 1034 and 1087:
- `1RB1LB1RC0LB0RD---1LE1RF0RD1LF1LE1RA`
- `1RB0LA1RC1RD0RD---1LE1RF0RD1LA0LE1RB`

Horizon 1200 leaves 14,817 scanner holdouts, mass 1,728,225, all a subset of the previous set. Use bound 2000 to absorb the late last-hole queries and blank-delay weight. The remaining growing residual is `1RB1LD1RC0LB0RD---1LE1RF0RD1RB1LA0RA`. C1 is the only hole.

At C0 let L be the tape strictly left of the head, nearest first, R the strictly right tape, nearest first. L begins with 1. Read R as a b c d e U with implicit zero padding. The exact macro returns are:

| Condition | Return |
|---|---|
| b=0 | enter B1 in 6 or 8 primitive steps with left stack 1::L and right stack 11::drop2 R; sweep B1 over leading ones of L, then return C0 |
| b=1,c=1 | L' = 1::L; R' = 01::drop3 R, cost 9 or 11 |
| b=1,c=0,d=1 | L' = 110::L; R' = 0::drop4 R, cost 7 or 9 |
| b=1,c=0,d=0,e=0 | L' = 11010::L; R' = drop5 R, cost 5 or 7 |
| b=1,c=0,d=0,e=1 | forbidden rejecting control 9 |

The variable B1 sweep terminates by induction on the finite left stack. All local returns are Lean definitional equalities over arbitrary untouched tails, including implicit zero-padding cases. The 21-control macro controller originally used left descriptor five runs, right descriptor three runs, both cap 13. The new certificate quotients that discovered graph.

## Safety-context quotient

For a reachable abstract triple relation S contained in Q × L × R, assign each left index l its signature {(q,r) | (q,l,r) in S}, and each right index r its signature {(q,l) | (q,l,r) in S}. Identify indices with equal signatures on their respective side. Equality makes S constant on each product of two equivalence classes: change the left representative first and the right representative second. Keep the union of all old inverse-pop edges between quotient classes. For a pop, any represented original edge starts at a representative with the same safety context, so every old successor maps to a safe quotient triple. For a push, choose a represented original push for the merged input/bit key; its inverse edge is retained, and the same rectangle argument preserves safety for every opposite-side context. Preserve the blank class as index zero and independently check its self-loops, the two designated initial pushes and their start triple. The latter check is necessary for arbitrary choices of quotient pushes at initialization. This is a certificate compression argument, not a claim that the two deterministic push functions are congruences.

The generator performs this exact quotient after original discovery and checks every populated successor, including initialization; the emitted Lean checker repeats all obligations, independently of the Python implementation. No change to the soundness theorem or original-table bridge is required. Row masks are checked against their explicit right-index lists. The existing 16-left-index chunking now gives four chunks per control. Locally, the 84-chunk proof and final combined theorem compiled in about 10 seconds using exact copied computational definitions (the previous 189 chunks were locally checked against reproduced definitions). The subsequent original-source run 46310148778 accepted the full macro closure and its source bridge.

- `Raw133MacroStack.lean`: sound macro-stack certificate calculus, sparse checked row masks.
- `Raw133OneRfMacro.lean`: exact source-table local equations, sweep, progress, arbitrarilyLong.
- `generate_raw133_one_rf_macro.py`: reproducible untrusted discovery and safety-context quotient; both original and compressed counts asserted.
- `Raw133OneRfCertificate.lean`: original zipper bridge and `BB6Generated.Raw133OneRf.safe` at weighted bound 2000, source-accepted in run 46310148778.

## Primitive FAR certificate compression

The same complete-context quotient applies to primitive-step FAR certificates, where the control component is the pair (state, scanned bit). If an original safe state pushes on one side and pops on the other, use a push from any old representative of the merged push key; the complete context equality first transfers the source triple to that representative. For each retained inverse-pop edge, transfer the other side to an old representative that supplies that edge. Original successor closure then gives a safe quotient successor. The blank class is numbered zero. No congruence of the original push function is needed. `far_compress.py` constructs the quotient and checks its entire finite successor relation; the emitted original `TwoSidedAutomata.check` still certifies every leaf. Only a shorter emitted UTF-8 certificate replaces an old certificate. This is opt-in for this exact Raw133 branch.

A local reproduction of the full-depth horizon-1200 scanner yielded exactly 420,985 nodes, 14,817 OPEN cylinders of mass 1,728,225, 87,060 last-hole and 301,567 cycle leaves. The independently reproduced discovery bank classified 5,083 late-state and 9,733 ordinary FAR leaves; the one other leaf is the special C-to-C macro. All 9,733 original and quotient graphs passed the independent successor check. The source-length selection replaced 986 certificates:

| Measure | Original | Selected |
|---|---:|---:|
| Stack states, summed | 73,945 | 66,485 |
| Safe configurations, summed | 501,766 | 408,958 |
| Inverse edges, summed | 116,646 | 107,680 |
| Trie constructors, summed | 2,239,108 | 1,473,710 |
| UTF-8 certificate text bytes | 20,883,617 | 14,268,557 |

Two exceptionally expensive block-RLE certificates shrink from 1,794,640 to 68,215 bytes (table `1RB0LF1RC0RA0RD0RE1LE1RF0RD---1LA0LF`) and from 1,813,045 to 146,006 bytes (table `1RB1LA1RC1LD0RD---1LE1RF0RD0LE1LB0RA`). This is a 31.68% aggregate certificate-source reduction, likely to reduce the worst elaboration loads substantially. It is a local computational observation, not evidence of source acceptance or new machine decisions. The existing run generator records the exact byte totals in `late_state_far_summary.json`.

## Least reachable subcertificate

After the complete-context quotient, discard inverse edges not required by any push reached from the blank start. With the quotient's fixed push function, start with the two blank loops and configuration (A,0,0,0). Each discovered triple obliges one push edge; adding it wakes every previously discovered configuration waiting to pop from its destination. Each discovered configuration is also evaluated against all currently retained opposite-side edges. This is a monotone worklist on a finite product: by induction all triples lie in the input safe relation and every edge lies in the input graph. The terminal fixed point is the least pair of state and edge subsets satisfying blank initialization, required pushes, and all successor obligations for the fixed push choice. Dense renumbering preserves the blank index. The resulting certificate satisfies exactly the existing original checker; no new trusted rule is introduced.

Alternating this trim with the context quotient can expose new identical contexts; retain only strict decreases in emitted UTF-8 source length, so optimization terminates. The full 14,817-open-cylinder scanner reproduction gives 5,083 late-state, 9,733 primitive FAR and one macro leaf. All original and selected certificates pass the finite independent checker; 48 additional certificates improve beyond the first context quotient. Selected totals: 66,389 stack states, 406,645 safe triples, 107,411 inverse edges, **14,124,788 source bytes** (previous selected total 14,268,557). The two previously extreme examples now emit 29,829 and 78,646 bytes. Both new certificates compiled locally against the authenticated 39-module original-source closure from artifact 15329259817; the exported NeverHalts and WeightedBound 2000 theorems report only propext, Classical.choice, Quot.sound. This is a performance/acceptance improvement, not a new parent decision.

Reproduce: run the existing discover binary on the exact parent with cut 6, horizon 1200, depth 6 and no targets/cycles; use its .open output with `python benchmark_far_trim.py --open /path/root.open --lean /tmp/Raw133TrimmedExamples.lean`. Without --open the script checks only the two extreme leaves. Compile the optional Lean output with the pinned toolchain and artifact's compiled import path. The existing opt-in context-quotient generator now uses the iterated minimizer. The ongoing full run remains pinned to the previous compressor; do not duplicate it merely for these modest additional aggregate savings.

## Remaining source obligation

The prior source attempts 1 and 2 ([46286384750](https://github.com/FlareZ123/bb6/actions/runs/46286384750), jobs 141419874930 and 141441972488) terminated with exit 143 after reaching generated leaves 201 and 175 respectively. Attempt 3, after targeted two-worker commit d97217d39f7def5c1d293adab429c8bcf628e2ea, failed step 8 on 29 November at 18:44:46Z, then stalled at the D3 artifact step. It was cancelled at 19:07:44Z; no artifact is available and the job-log endpoint still returns 404. The exact failure remains unknown. The quotient reduces the macro-check cost but does not establish that it caused the earlier failure or remove the need for a usable diagnostic. Focused original-source validation of the 50×79 macro certificate passed as run 46310148778; both proof artifacts are identified above. The selected-root summary must show `frontier_count=0`, `parent_cover_emitted=true`, and standard root axioms before the six-hole child Cover can be joined by Agent17. The 37 global residuals are unchanged.
