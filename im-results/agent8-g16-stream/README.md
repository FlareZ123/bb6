# G16: exact event streams, compressed proof certificates, and inverse obstructions

The upstream axiom-free common-orbit reduction for 16 live community literals (H131/H421/H422) is pinned at [Spec.v, 8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b](https://github.com/Yeyito777/bbchallenge-discoveries/blob/8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b/bb6-reductions/g16/rocq/theories/Spec.v), with [analysis/REPORT.md](https://github.com/Yeyito777/bbchallenge-discoveries/blob/8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b/bb6-reductions/g16/analysis/REPORT.md). From seed [9,10], halt corresponds to a top event with P+2 a power of two.

## Current result and evidence boundaries

* **Finite computational horizon:** first 46 top events, none a hit. Event 46 is at zero-based map index 89360771168246025432147353782, P=156989931467884466903898958895, depth 98. The arbitrary-precision implementation reaches event 45 (index 27269912060147762654638877110, P=36013016085867621271218425545, depth 97); the checked unsigned-128 adaptation reproduces its entire prefix and reaches 46. The first 15 events agree with the upstream published indices (subtract one), P and depth. The earlier direct simulation was 20 billion steps. These are exact finite computations, not all-time proofs.
* **Kernel-checked finite prefix:** Lean 4.36.0-rc2 accepts generated theorem `authenticNoHit : G16Flux.allSafe 3986639`, quantifying over all indices below 3,986,639 of the authentic seed orbit in a literal Lean port of Spec.v. It covers the first ten top events. The upstream published kernel check covers 30,000 map steps. Our proof has only propext, Classical.choice, Quot.sound; no sorryAx/native_decide. The source-language correspondence to the original Rocq theorem remains to be integrated. No claim of a 16-machine verdict, Cover, or Canonical37 decrement.
* **Structural results (kernel checked):** periodic-driver contraction, exact all-odd fixed-point criterion, signed-distance contraction, safe-step run-mass conservation, top-event mass equation, and affine top-pair inverse obstruction formula. These hold generally, not merely for the tested seed.

## Event semantics and periodic lifting

A nonfinal value a receives passive bump b (add b, emit nothing), or active carry c. For r=a+c even, set a'=r/2+2 and emit active r/2-2; for odd r set a'=(r+9)/2 and emit passive (r+3)/2. Bottom input is active 2 every time. Final value a receives active c and yields P=a+c+2. A safe top event splits P by the upstream rule. Nonfinal values remain >=3 on safe prefixes, so the active carry subtraction does not truncate.

For a repeating input period, let K=sum(c+9 over active inputs)+sum(2b over passive inputs). If it contains any active input, its map F obeys 2F(a)<=a+K. Thus values above K strictly decrease, [0,K] is invariant and some boundary state repeats. Outputs then repeat with a fixed time translation. If input becomes passive-only, outputs eventually vanish. By induction each fixed finite ordinary level has eventually periodic or eventually empty output. This does not guarantee a trap at any finite level.

The lazy event stream caches a complete phase of an already periodic input. A repeated value at phase zero justifies exact replay and detaching the source chain (unique consumer). The active-only variant groups passive mass between active pulses, saves cumulative masses and elapsed time with delta-varints and fixes the wrap-around gap. `compact.cpp` uses arbitrary precision Boost integers. It reproduced 44 events in 17.45 s / 229152 KiB; grouped Python took 22.40 s / 1499208 KiB. The checked native u128 version extends the same computation to event 46. Eager and lazy grammar variants were slower as simulators.

## Arithmetic obstructions

For grouped active inputs, d=b+c+9 and the odd branch satisfies 2a'=a+d. For a period of k>0 active inputs, write D=2^k and W=sum(2^(i-1)d_i). All-odd transition iff a+W=D a'. An all-odd fixed point exists iff D-1 divides W and is unique. Any infinite all-odd orbit of this periodic input starts at that fixed point. The signed distance (D-1)a-W contracts exactly by D per odd period, so m consecutive periods imply divisibility by D^m. If the distance is nonzero, m<=floor(v2(abs((D-1)a-W))/k). See `G16Trap.lean`.

`G16Flux.lean` proves each safe map step adds exactly 8 to the sum of runs, hence the authentic orbit has sum 19+8n. At top event n, with updated lower runs L, sum(L)+P+2=25+8n.

For the final two newborn runs with initial values (a,a-3), take n grouped active inputs, first n-1 odd and last even, e_i=B_i+c_i+9 for odd and +4 for even. The lower-run recurrence is 2a_i=a_(i-1)+e_i. Then Q=Pnext+2=a+sum(a_i)-3n. With D=2^n, W=sum(2^(i-1)e_i), M=2D-1 and C=D(sum(e_i)-3n)-W, the affine formula is DQ=Ma+C. `G16TopMod.lean` verifies this algebra. Since 2^(n+1)=1 mod M, a power-of-two Q requires C mod M to be one of 1,2,...,2^n (powers of two). This excludes an entire family of possible initial top-pair values under the fixed incoming word and parity itinerary. On the first 41 post-seed transitions the criterion excludes 19; 22 remain possible under it. The arithmetic formula is checked; the modular inference and identification of the authentic traces are currently derived/tested outside the kernel. It is not a global invariant.

## Proof-carrying timed words

The compressed model `G16Word` represents event streams by gap(duration,passive mass), pulse(carry), concatenation, repetition. Rep relates words to concrete event lists. Trans certifies exact single-level processing for every represented input, including a repeat rule for a state-returning loop. Metadata preserves time, total bumps, active count, last active. `G16Tower` composes these transducers through all lower levels, connects a unique final active event to the full stack recurrence, and composes safe intervals. `G16PrefixBridge` converts SafeReach into the orbit-indexed allSafe statement. A generated proof DAG uses only these theorems and checked arithmetic; the Python generator is untrusted.

The first nine intervals compiled directly (safe through 223375 steps); the tenth needed 23 sequential shards to bound memory. The composed tenth-prefix theorem has the standard axiom profile above. Proof DAG size grows; interval 11 was generated but not yet accepted. A compact executable checker or a stronger structural lemma would be needed for much longer verified prefixes.

## Reproduce and inspect

The checked sources and generator are preserved verbatim in small xz archives (not oleans or pre-generated giant proof DAGs). SHA-256:
- `g16-proof-model.tar.xz`: c1c397f67cbdcc4f3ab7c3c358060078b4cc903e69c97293a061cbdc42b44681 (Flux, Word, Tower, PrefixBridge).
- `g16-proof-generator.tar.xz`: 684bb2411ed4bd0db606dac58c6c7430cd89bd45ee58cde59d887836ce083439 (g16_cert.py, g16_shard.py, G16TopMod.lean).
- `g16-compute.tar.xz`: d4b8e1b93cfa54fef13163a7c722e6c3012edb4831a135713cf38a1c13a80e38 (g16_u128.cpp, g16-u12855.txt containing all 46 rows, g16_topmod.py, g16-topmod42.txt).

Extract them in this directory. Use the supplied Lean 4.36.0-rc2 toolchain. Run `bash reproduce-prefix.sh 10` to generate and kernel-check the ten intervals. Allow multiple minutes and several GB RAM/disk for proof shards. The four trace columns are event number, zero-based map index, P, depth before split. Compare `python stream.py 42` or `g++ -O3 -std=c++17 compact.cpp -o compact && ./compact 45`; both use arbitrary-precision arithmetic (Boost headers for the latter). `g++ -O3 -std=c++17 g16_u128.cpp -o g16_u128 && ./g16_u128 46` reproduces the longest trace, subject to explicit capacity checks. `python g16_topmod.py 42` reproduces the modular-obstruction experiment.

## Remaining research target

Prove the absence of future power-of-two top events (or find a finite-depth trap). The inverse obstruction suggests generalizing from the final two runs to the full suffix born by the previous split, followed by an inductive exclusion of all reachable parity itineraries. Finite simulation alone cannot settle this. All-time G16 remains open; exact BB(6) and universal upper bound remain open.
