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

* [F224Clock.lean](F224Clock.lean) adds WordClock, macro_word_clock, WordClock.macro, macro_clock_unique, macro_count_pairs, macro_count_tiles and normal_span. Local Lean 4.36.0-rc2 accepted these against the literal copied original Scan, Sweep, Macro, WordStep declarations (no substitute axioms). Axioms: propext and Quot.sound, with Classical.choice additionally in macro_clock_unique; normal_span uses only propext. Source-closure CI 47676980889 first failed before Lean due to duplicate module names Raw131F224. The root-specific override in f2cd10a5dfb55114033ae6896dec1b67db91c1c2 selects the exact Agent46 source. Full closure is separate from the local isolated-declaration check.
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
