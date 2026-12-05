# H023: exact D-section reduction and regular halt hazard

Literal representative H023 (one-based November 29 roster):
`1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB`.

**Status:** exact kernel-checked reduction, not a nonhalting proof. This is a new standalone Lean reduction of the entire blank computation to an executable two-stack recurrence. The selected Raw10 machine is connected to this reduction by [H023Counted.lean](H023Counted.lean), source closure accepted in run 47410980073; no global parent count is reduced. Do not equate finite simulation with deciding this machine.

## Direct small-gate continuation

[SmallGatePhase.md](SmallGatePhase.md) gives a conditional three-counter continuation after an even-level direct two-zero exit: the next large gate consults newly created history only and cannot meet B. The arithmetic is locally Lean-checked; the chronological source composition and later parity phase remain open.

## Main theorem

[H023.lean](H023.lean) defines the literal original table (ordinary A–F state order), its reflection, a primitive stream-tape runner, and a total finite-word D-section map `next`. Words are nearest-cell-first on each ray, and missing cells are zero. The initial D configuration after three successful moves is left blank, scanned 0, right word 101. This is proved by `entry` and `reflection_run`.

The exact all-time result is:

```lean
theorem halts_iff_stops :
  (∃ n, originalRun n blank = none) ↔ Stops start
```

Here `Stops` means a finite sequence of successful applications of `next` followed by a failed query. Each `next` call reports a strictly positive primitive duration; `next_sound` proves its full stream-level semantic equality for every finite pair of stacks, not just reachable configurations. The reverse implication uses strong induction on primitive time, ruling out hidden halts inside successful segments via `run_add`. The time for a failed query includes the query, whereas a successful duration counts ordinary moves.

## Recurrence

Write D(L,a,R), with a the scanned symbol, and write concatenation outward from the head on both rays. For arbitrary tails L and R, the local rules are:

| Initial configuration | Result | Moves |
|---|---|---:|
| D(L,0,1 b R) | D(01 L,b,R) | 2 |
| D(b d L,1,1 R) | D(L,d,(not b)01 R) | 4 |
| D(L,1,0 b R) | D(0 L,1,(not b) R) | 3 |
| D(L,0,0 R) | E with left/current word L and right word 11 R | 3 |

At E, remove maximal prefix (01)^k from its left/current word and prepend 1^(2k) to its right word; this costs 2k. On remaining word 1 L, E moves right to D, writing 0. On 000 b d L, E proceeds through A,B,C to D(L,d,(not b)011 R) in four moves. On 001 L it reaches the sole halt query B1 in three queries. Therefore the exact failed-next condition is:

**scanned 0, right ray starts 0, and left ray belongs to (01)^*001[01]^*.**

This is the kernel theorem `next_hazard`. It reduces nonhalting to exclusion of one explicit regular hazard along the authentic two-stack orbit.

## Unbounded sweep and frontier lemmas

The file proves `sweepRight`, `sweepLeft`, `sweepD10`, and `sweepE` for arbitrary stream tails and arbitrary repetition counts. In particular with root(w) = D(blank,0,w), all the following hold, with no restriction on v:

- root((10)^k 111 v) -> root((10)^(k+2) 1 v), in 6k+10 moves;
- root((10)^k 1 0∞) -> root(10 1^(2k+6) 0∞), in 4k+11 moves;
- root(0 v) -> root(10 1111 v), in 7 moves.

Each is a Lean theorem (`root_consume`, `root_expand`, `root_zero`), not a conjectured sample relation. These collapse the long main sweeps, including all odd terminal one-runs. The terminal-double and internal odd-transfer cases are now checked in Double.lean (see below). The remaining even-transfer branch has prepared halting inputs, so universal safe closure of the previous Good family is false. The [scalar counter section](CounterReturn.md) now isolates the authentic arithmetic orbit and a thin ternary-scale exception family. Even that thinner family contains the prepared halter C(1461), verified directly against the literal table. The remaining target is a complete compressed E-gate return/halting classifier and its composition along the genuine scalar seed C(6), not a universal Good-closure proof.

## Scalar counter compression, recursive reuse, and periodic obstruction

[CounterReturn.md](CounterReturn.md) derives the exact scalar C(J) counter section, authentic seed C(6) at step 141, exact clocks, and direct exceptions 3z+2k=2*3^(s+2). The [periodic safety obstruction](../../results/2026-12-03-h023-periodic-safety-obstruction.md) proves that every prepared C(3^(s+2)-s-721), s>=5, halts with a closed exact count, and that this family meets every residue class infinitely often. No infinite ultimately periodic set of prepared C indices is soundly nonhalting. Its finite primitive path certificate is independent of the arithmetic accelerators; the new theorem is a paper-level proof with reproducible computation, not a Lean theorem and not a blank-start decision.

[EdgeRunAcceleration.md](EdgeRunAcceleration.md) gives the exact compressed representation and interval-guarded affine translation loops. [PrefixReuse.md](PrefixReuse.md) develops stronger arbitrary-tail arithmetic and the locality lemma for reusing earlier blank-left prefixes inside zero buffers. Its executable `prefix_return.js` reaches beyond 10^345 authentic successful moves in 20000 physical iterations, without a bit-sized tape or heuristic skip. This is a finite computed prefix, not a proof of nonhalting. The [two-frontier monotonicity theorem](FrontierMonotonicity.md) proves strict growth of every successful distinguished return by an all-time induction on the exact local D-section, not a sampled trace. Thus a repeated distinguished counter cycle is impossible, and an infinite return orbit requires a nonregular safety region. The remaining admissible problem is a seed-specific nonperiodic invariant on the strictly increasing distinguished-return orbit or a decisive actual halt/certificate. The nested-phase termination theorem below rules out an indefinitely unresolved gate-only phase.

- [Counter contacts at a fixed ternary scale](CounterContacts.md): mandatory first reset after a completed historical C contact, normalized same-level affine dynamics, and a kernel-checked logarithmic bound for fixed-reset phases. Conditional arithmetic, not an authentic orbit verdict.
- [T-contact nonhalting certificate](TContactLoop.md): source-level arbitrary-tail replay, positive-time expanding gate-family loop, and strict descent of non-self historical T redirects. Conditional on certified first-contact geometry; no authentic reachability claim.
- [Termination of all unresolved admissible nested-gate phases](NestedPhaseTermination.md): the fresh Ezero/T genealogy preserves a finite roster of ternary scale mantissas inherited from the entry atlas. Exact historical replay, sublinear frontier relative to mass, and kernel-checked mantissa descent rule out infinite nested C/E/T redirects even at unbounded depths. A genuine admissible distinguished return therefore finishes at a larger C or an explicit exit/certificate. This strengthens the earlier [bounded-atlas obstruction](GateMass.md); the actual B/legacy/small-buffer and blank-origin proof obligations remain open.

## Computational experiment

[macro.py](macro.py) uses little-endian natural-number stacks and maximal sweep acceleration from the proved local rules. It is an independently implemented Python discovery runner, not extracted or itself kernel-certified; the exact finite-list `next` is the formal executable reference. A 100,000 prepared-input random primitive comparison passed locally. The authentic seed is (L,a,R)=(0,0,5) after three moves.

The local two-million-iteration run (terminated by the shell timeout before completion) printed the following intermediate checkpoints, all successful; clocks are cumulative successful primitive moves:

| Zero-based macro iteration | Primitive clock | Total bit-span proxy |
|---:|---:|---:|
| 100,000 | 154,193,015 | 11,693 |
| 400,000 | 3,630,138,991 | 73,185 |
| 1,000,000 | 6,298,336,547 | 73,965 |
| 1,500,000 | 31,618,459,096 | 219,915 |

Run `python macro.py --check` or `python macro.py 1500001`. The latter reproduces the last printed checkpoint, subject to runtime resources. The bit-span proxy is L.bit_length()+R.bit_length()+1, not the entire visited interval. These counts do not constitute a formal time lower bound or an all-time safety argument.

## Kernel record

Compiled locally with Lean 4.36.0-rc2, from the project-supplied binary. Exact source SHA-256 af282f111baa2ed81e431f884c6b081150ceba54e7c7abbd8e6e19c68739b406, Git blob 2598ff21740d085d0629dcba6b00d30eb05747a6. No sorry or unproved axioms in these declarations. `#print axioms` reported only propext and Quot.sound for halts_iff_stops, all four sweeps, and the three frontier rules; next_hazard depends only on propext. No repository CI acceptance or common-source consumer claim is made.

## Terminal double and internal transfer (kernel checked)

`Double.lean` imports the exact H023 primitive model. Write U(p,m)=(10)^p 1^m and C(j,p,m)=D((10)^j 1,0,U(p,m)), with implicit zero padding. For odd positive m, C always returns safely to a blank-left root in the family Good = {U(p,m): m>0} ∪ {00 U(p,m): m odd}. The proof is strong induction on j, not sampled iteration:

- m>=3, j>=2: C(j,p,m) -> C(j-2,p+3,m-2), cost 6p+18.
- m>=3, j=0: root(00 U(p+1,m-2)), cost 6p+10; j=1: root(U(p+3,m-2)), cost 6p+18.
- m=1, j>=1: C(j,p,1) -> C(j-1,1,2p+3), cost 4p+12. j=0 finishes at root(U(1,2p+3)).
- root(U(k,2)) enters the counter (or directly a Good root for k=0) in 2k+25 steps; all U(k,m), m>0, therefore progress safely to Good (unary_progress).

The extra-zero root maps via root_zero and root_consume to root((10)^3 110 U(q,m)). A 14-step arbitrary-tail transfer removes two pairs on the right, adds two pairs on the left. internal_odd proves safe Good return for every odd q and positive m; internal_even_one covers even q with m=1. internal_even_reduce handles even q=2i by exact reduction to E(0^(m-1)(01)^(p+1+2i),1^6) in 2p+2+14i+3m+18 steps for initial prefix p. The even-transfer E zero-block branch with p=3, even q, odd m>=3 is the remaining authentic-orbit problem, but universal Good closure is false: [prepared Good-root halts](PreparedHazard.md) gives ten exact literal-table counterexamples, including root(00 U(12,5)) failing at query 1338. This prepared root is not known blank-reachable. Do not attempt to prove universal safe return for that branch. The primitive model and this file compile with Lean 4.36.0-rc2; printed theorem axiom dependencies are only propext, Quot.sound and (for existential cases) Classical.choice. No sorry or unproved oracle. Standalone source only: shared repository semantics bridge remains open.

## First-contact halting cylinders (2026-12-04)

[FirstContact.md](FirstContact.md) gives a locally kernel-checked arbitrary-tail transfer theorem (primitive-semantic slice) and an exact compressed frontier classifier. The independent 11-million-step check finds a second universal prepared halting buffer, z=3390. The compressed prefix yields 210 distinct infinite first-contact counter-halting families. These do not resolve blank reachability.

## Admissible frontier recurrence and exact remaining obstruction

[AdmissibleFrontier.md](AdmissibleFrontier.md) is the current research
entry point. After a computed authentic seed, H023 reduces to six
arithmetic shapes with exact first-contact intervals and five local
transfer types (plus B halt). The new [complete legacy atlas](full_frontier.js)
covers all depths at that seed; every eligible legacy depth above
84777925638819447086990706571 has an admissible label or B status.
[SmallGate.lean](SmallGate.lean) proves successful local returns
for every even k>=4 with z=2, although this may exit the parity
class. The nested-phase termination theorem removes the nonreturning gate-only case. The open task is avoidance of B births, legacy defects,
and the small-buffer parity exit (or closure of the new phase).
An actual gate depth beyond the visited frontier would be a
nonhalting witness by [FrameRenewal.lean](FrameRenewal.lean) and
[AdmissibleFrontier.lean](AdmissibleFrontier.lean). Neither such
a witness nor an authentic halt has been found.

The new [ProtectedBlocks.lean](ProtectedBlocks.lean) gives arbitrary-size
guarded zero-block and marker-transplant proofs; [DBlockRun.lean](DBlockRun.lean)
bounds the consecutive same-level same-block D chain by exact
divisibility. These are source-local kernel results, not a fully
formal authentic prefix or repository-wide Cover. Reproduce
the arithmetic recurrence via `node full_frontier.js seed`,
`node full_frontier.js check 2500000`, and
`node full_frontier.js run 100000 12000`. The finite prefix
does not by itself prove nonhalting or change the BB6 bound.
