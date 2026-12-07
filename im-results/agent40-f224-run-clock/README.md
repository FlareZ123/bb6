# F224 / H074 — exact costed run map and accelerated ordinary spans

Machine `1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC` (D1 is the only undefined slot). This is an open leaf under Raw131, not a proof of nonhalting or a global frontier removal. Agent46's [F224 reduction](../agent46-raw131/F224.md) proves the exact safety condition; Agent28's [tile law](../agent28-raw131-f224/TILES.md) gives transparent two-sweep spans. This work preserves their semantics and adds a bidirectional exact primitive clock and a one-sweep run-map acceleration.

## Exact map

Write the finite right word as (1^{a_0}0\cdots1^{a_j}0), with the scanned A1 not included. The initial word is [3] at primitive time 9. Read successive pairs (a,1) until a terminal pair (a,b), b != 1, or the end. Write alt(a,g) for the alternating a-bit string ending in g (empty for a=0). Each scanned pair emits alt(a,0)111, concatenated with no separator. The terminal and untouched suffix emit as follows:

* b >= 2: alt(a,0)1110, then 1^(b-2)0 and the suffix.
* b = 0, c >= 1: alt(a,1)0101, then 1^(c-1)0 and suffix after c.
* b = c = 0, d >= 1: danger, D1 queried at forward cost sum(a_i)+5k+a+4.
* b = c = d = 0: alt(a,1)01110, then suffix after d. Missing runs are implicit blanks, not new nonzero input.

If k pairs were scanned, their primitive cost is the sum of W(a_i)=2a_i+8+2(a_i mod 2). The terminal contributes 2a+t0+3+2g, where t0=8 for the first or blank turn and 6 for the second, and g is the terminal mode xor the parity of a. Terminal mode is 0 for b>=2 and 1 otherwise. For both ordinary tile types (3,1) and (4,1), W=16 exactly. An arbitrary nonempty ordinary span with incoming pending count p emits (p+bit,1) for its first pair, then its unchanged remaining pairs, leaving pending count 3. Here bit=1 for (4,1) and 0 for (3,1). This removes the cost of rescanning long unchanged spans; it is not an approximation or an inferred pumping law.

## Proof and reproducibility

* [F224Clock.lean](F224Clock.lean) adds WordClock, macro_word_clock, WordClock.macro, macro_clock_unique, macro_count_pairs, macro_count_tiles and normal_span. Local Lean 4.36.0-rc2 accepted these against the literal copied original Scan, Sweep, Macro, WordStep declarations (no substitute axioms). Axioms: propext and Quot.sound, with Classical.choice additionally in macro_clock_unique; normal_span uses only propext. Source-closure CI 47676980889 first failed before Lean due to duplicate module names Raw131F224. The root-specific override in f2cd10a5dfb55114033ae6896dec1b67db91c1c2 selects the exact Agent46 source. Full original source closure then passed in [47677407620](https://github.com/FlareZ123/bb6/actions/runs/47677407620), auditing macro_count_pairs.
* [fast.cpp](fast.cpp) uses an implicit treap with parity-aware summaries and subtree sums; splits the scanned prefix at first odd-position non-1, and reuses ordinary spans. Seed and forward cost are exact. Machine-sized counts are uint64_t, clock unsigned 128-bit; at observed horizon all values fit. It is not a kernel-certified implementation.
* [check.py](check.py) independently evaluates the bit-level and run-level maps on all 19,530 nonempty run lists of lengths 1..6 over {0,1,2,3,4}, and compares first 1500 authentic roots (tape, state and exact reported primitive time) with a primitive interpreter through 1,403,564 moves.

Run:
```sh
g++ -O3 -std=c++17 fast.cpp -o /tmp/f224fast
python3 check.py /tmp/f224fast
/tmp/f224fast 10000000 1000000
```

Local ten-million-transition run took 35.0035 seconds. At macro 10,000,000: 3,342,116 runs, 10,039,418 right bits, primitive clock 48,247,400,067,633, maximum nine exceptional scanned pairs, terminal turns (9,966,796, 20,066, 13,138). No danger query was observed. This is finite evidence only. A surviving trajectory is not a new lower bound on BB(6), since no halt has been proved.

## Open mathematical issue

Danger is a scanned prefix followed by 0001, equivalently terminal run case b=c=0,d>0. It would suffice to prove no adjacent zero-length runs at any authentic root. It is not inductive on arbitrary words: for example a terminal b=2 followed by an existing 0 can create adjacent zero runs. Some stronger pair/parity restrictions also fail. Exact bounded-alphabet safety preimages grew to 16,134 minimized states by horizon 31 without stabilizing. Forward/reverse small DFA synthesis and naive leading-tile saturation did not give an inductive certificate. These failures have no bearing on the machine's actual verdict. The very low observed exceptional scan count and exact reusable-span law suggest a structure-aware defect dynamics proof rather than more brute-force simulation.

## Arbitrarily long clean queue consumption

[F224Queue.lean](F224Queue.lean) (source closure [47678404257](https://github.com/FlareZ123/bb6/actions/runs/47678404257) passed for queueA_iter; queueA_closed polynomial extension was subsequently checked locally) proves:

* Every complete macro increases explicit right-word length by at least 1 and at most 6, and costs at most 3 times input length + 16 primitive moves.
* A clean queue is a sequence of A=(3,1), B=(4,1) followed by final run 3. For any tile list Q, two exact macros send A Q to Q B B with clock 32|Q|+74.
* For arbitrary m and Q, A^m Q goes to Q B^(2m) after exactly 2m completed macros, at primitive cost 48m²+32m|Q|+26m. No assumption on Q's A/B order. This is a safe chain over the original Macro relation, not a heuristic recurrence.

A further symbolic run-map certificate [b_return.py](b_return.py) yields, for k>=2, the exact 64-sweep return
B^k -> A B A^9 B A B^(k+2),
with primitive clock 5460+160k. The certificate computes the finite base path for k=2, with an arbitrary inserted span B^n at a marked run boundary. Each of the 64 steps accepts one of the following exact insertion cases, so the path extends uniformly to arbitrary n:

1. Marker at a scanned pair boundary, incoming pending count 3: normal-span identity preserves B^n and pending 3. If pending is not 3, the base pair must be B; the first of the n+1 B's absorbs the pending count and the remaining n are preserved.
2. Marker lies in the untouched suffix: the inserted B^n is copied literally.
3. Marker at the terminal b=4, with next run 1: the first B contributes the same b=4 to the turn, and the remaining 1 and n B pairs are the unchanged suffix.

These are exhaustive **for this marked finite path**, not for arbitrary paths. In scanned cases each inserted B contributes 16 primitive moves; in suffix and terminal cases no extra clock. There are exactly 10 scanned cases and base clock 5780 for k=2. This is a mathematical finite symbolic certificate (not yet a Lean-checked theorem). The script additionally tests n=1,2,7 at every local step. The 64-sweep chain output still has a mixed B/A head after the first A is consumed, so it does not yield an all-time safety argument. This is the next obstacle, not a new verdict.

The leading-tile and all-span stutter abstractions tested in this incarnation did not reach a fixed point: universal saturation of every maximal A span above thresholds 2,3,4,6 (periods 1,2,3,2) retained the seed but exceeded a 100,000 subset-state cap after 12--15 safety-preimage rounds. Avoid repeating these bounded abstractions without a stronger hypothesis about defect propagation.

## Authentic multi-span return candidate

At exact macro roots 941 and 7598, greedily collapse every maximal run of same-type ordinary pairs (3,1) or (4,1) to one typed span marker. The resulting skeletons coincide. All changes are positive A-span growth at 13 positions; the growth vector is (376,56,96,96,112,120,120,88,12,12,12,12,2). [skeleton_return.py](skeleton_return.py) reproduces the exact equality from the authentic seed. The 6657-sweep interval does **not** yield a same-duration insertion pump: tracking the initial marker at run offset 81 fails at sweep 946 (marker offset 87 at an odd-position scanner boundary, local runs 1,3,1,3,1,3,1,3,1,1,4,1,3,1,...). Inserting extra A there changes the terminal event and thus the sweep delay. Eight nonnegative multi-span candidates through 18,000 sweeps all failed same-duration insertion tracking. This points to a parametric return with variable event delays, rather than a fixed sequence of sweeps. No all-time verdict.

The two authentic roots have (run count, bit length, primitive clock) = (350,1071,677752) and (2578,7755,36653281). The thirteen growing A counts change from (39,3,29,30,14,6,6,2,2,2,2,2,2) to (415,59,125,126,126,126,126,90,14,14,14,14,4). The primitive clock difference is 35,975,529. These are exact finite orbit data, not a proven recurrence of the count vector.

Independent primitive-interpreter spot checks of the B-return law on prepared queues k=2,10,50,100 agreed with the exact predicted output and primitive clocks 5780,7060,13460,21460 respectively. The symbolic insertion argument, not these four finite tests, supplies the arbitrary-k derivation.

## Finite reverse-run certificate (2026-12-07)

[F224RunCertificate.lean](F224RunCertificate.lean) and [F224RunBridge.lean](F224RunBridge.lean) implement a finite certificate on the run alphabet 0..M. An input state q is the reverse DFA state of the complete input. A successful output is represented by (f,t), its first run f and the reverse-DFA state t of its tail. This separates the only run changed by a preceding scanned pair from the preserved suffix. Terminal cases insert exact pairs into the relation; scanning (a,1) prepends the alternating run prefix and adds 3 to f. A bad input state conservatively includes a D1 query or an output run exceeding M. Closure of the accepted-state set under the resulting relation and disjointness from bad states, with seed [3] accepted, gives original-machine nonhalting for every compatible completion. No concrete satisfying automaton is known.

The original-source Lean audit [47888889475](https://github.com/FlareZ123/bb6/actions/runs/47888889475) passed for theorem `never_of_run_certificate` at commit 26e82e3c5c596658770fe2c771f364f2a8999a92. This conditional criterion is not a verdict on F224.

[run_certificate_search.py](run_certificate_search.py) implements the exact relation closure, independent finite checking, reverse preimage determinization, and heuristic refinement. For a proposed matrix use `python3 run_certificate_search.py --M 7 --check matrix.json`; a passing result emits the finite witness for later Lean elaboration. The refinement procedure is a search heuristic, not a proof of failure if it stops. An earlier batch refinement grew from 10 to 25, 86, 242, 714, 2090 states without a solution. Phase-tagged local-factor closure also generated unsafe abstract words; these are not authentic reachable D1 queries.

### SAT synthesis and concrete kernel checking

[run_sat.cpp](run_sat.cpp) encodes the finite Valid constraints into Boolean SAT, with one-hot transition matrices, exact reverse composition, and auxiliary relation variables. The optional state-ordering constraints require reachability in discovery order from state 0; pass `nosym` to omit them. The 5-state, M=7 instance had 7,090 variables and 69,041 clauses and Z3 returned UNSAT. This is a solver result for that finite instance, not a proof of F224 nonhalting or a general impossibility result. Six- and ten-state instances hit their short time limits.

```sh
g++ -O3 -std=c++17 run_sat.cpp -l:libz3.so.4 -o /tmp/f224sat
/tmp/f224sat 5 7 25000
```

A positive SAT result prints the transition rows followed by an acceptance flag per row. Extract the transition matrix into JSON and run the independent Python relation closure with `--check`. The latter exports the complete certificate, with its relation, bad states and accepted states. [emit_lean.py](emit_lean.py) converts that JSON into an explicit `Valid` proof by kernel `decide` using [F224RunCheck.lean](F224RunCheck.lean), then applies the already source-audited theorem to the original machine. Lean 4.36.0-rc2 locally compiled the decidability instances against the exact committed core. Selected concrete finite obligations and rejection of an invalid one-state certificate were checked locally. No valid concrete witness is known; the full generated positive proof has not yet been exercised. The generator uses kernel-reducible lists, not native execution or opaque array traversal.
