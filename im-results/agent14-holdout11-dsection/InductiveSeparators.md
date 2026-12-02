# H011: exact odd-round domain and two local-language obstructions

Machine: `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB`. This remains a live, unresolved holdout. These are intermediate proof-search results, **not** a halting or nonhalting proof of H011, nor a reduction of the global conditional BB(6) parent count. They use the existing source-connected D0 phase semantics and the synchronous round relation in [SynchronousRounds.md](SynchronousRounds.md). No new Lean kernel verification is claimed.

## Exact odd-round domain

Let V = [01]*#1[01]*, the valid odd-right configurations; D0 seed #1111111 at time 23 lies in V. Restrict the 53-state padded synchronous round relation C to V on input and output and minimize. The resulting C_odd has 51 states including its dead state. On V, every nonhalting right/left round returns to V by the D0 phase theorems. Thus restriction does not omit any possible successor of the authentic seed.

For any padding-saturated language D of odd configurations, compute its exact predecessor language by projecting the input component of the synchronous product C_odd x D(output), determinizing and saturating outer zero padding. Define U_0 = H intersect V and U_(i+1) = U_0 union Pre_C_odd(U_i). Induction on i proves U_i is exactly the odd D0 configurations reaching the right-phase hazard after at most i complete normal rounds. [phase_relative.py](phase_relative.py) implements the direct projection without materializing the two intermediate rational-language preimages. The independent local reconstruction gave the following minimized state counts, with the seed excluded in every case:

| i | States |
|---|---:|
| 0 | 8 |
| 1 | 290 |
| 2 | 3008 |
| 3 | 28764 |

This is a sharper exact negative oracle for inductive-invariant synthesis than isolated sample negatives. The computation was first run against a manually reconstructed copy of the existing transducers; the portable script imports the repository implementations directly. Counts are computational results, not new kernel theorems. Seed exclusion for finite i is not all-time avoidance.

## No invariant in two local-window families

For a normalized finite tape word w, define F_k(w) to be all length-k substrings in zero^(k-1) w zero^(k-1), together with zero^k. A raw k-local invariant on V is a language {w in V : F_k(w) subset A} for some set A of allowed windows, on all normalized configurations (equivalently all their zero-padded representations).

A second family uses side-tagged maximal-run tokens (separate left and right sides plus #). Encode one-run lengths 1..12 exactly, all larger modulo 6 above 12; zero-run lengths 1..6 exactly, larger modulo 2 above 6. Pad with k-1 distinct start/end marker repetitions. The language again consists exactly of words all of whose k-token windows belong to an allowed set.

For either family, assume an invariant contains the authentic seed and is inductively closed under all normal odd rounds, and excludes H. Every window of each of the first s authentic odd states must belong to A. Now replay a finite list of valid round pairs (a,b) in which every window of a has already been forced into A. This forces membership of a in the candidate and then of b by inductiveness, so every window of b also belongs to A. Finally, if every window of an actual hazard h is forced into A, h necessarily belongs to the candidate, contradiction.

The compressed [factor_obstruction.txt](factor_obstruction.txt) gives two finite certificates. Each side of a slash is a list of alternating run lengths starting with a one-run (base-36 single digits); slash denotes #, empty left is allowed. Each normal pair is checked via the D0 arithmetic and primitive table, not by trusting the widening search. The final hazard is checked by the actual primitive halt query. [verify_factor_obstruction.py](verify_factor_obstruction.py) replays them using the repository phase module. The full searches had hundreds of edges; backwards dependency slicing retained just 68 and 19 implications.

| Family | k | Authentic seed states | Exact pairs | Forced bad right runs (left empty) |
|---|---:|---:|---:|---|
| Raw bit windows | 30 | 60 | 68 | 5,2,8,2,20,1,4 |
| Capped run-token windows | 5 | 48 | 19 | 5,2,8,2,8,1,4 |

The same certificates exclude smaller k within each precisely defined family: any shorter-window test is expressible by requiring that all longer windows contain only permitted shorter windows, including boundary padding. These obstructions do not apply to arbitrary DFA invariants, count-based invariants, larger window families, or refined token alphabets. The forced hazards are **not claimed reachable from the seed**; they are necessarily admitted by any candidate in the restricted family because of its local abstraction.

## Next decision edge

Use whole-word inductive separators with exact C_odd closure and U_i negative languages. Bounded DFA synthesis and state-merging with implication counterexamples have not yet produced a closed separator. Do not retry mere local window widening at widths already excluded. A candidate is a proof only if its seed membership, disjointness from the actual hazard, padding saturation and full synchronous product closure are all checked. A complete formalization of the C_odd phase correspondence remains a separate source/kernel gate.
