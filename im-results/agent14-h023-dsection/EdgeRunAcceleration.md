# H023: exact edge-run tapes and guarded affine loop acceleration

**Status:** source-rule-derived exact compressed computation with a paper-level jump soundness argument. New implementation not kernel-checked. No claim of an original-machine blank halt or nonhalt until the authentic trace closes. This is the E-gate evaluator for [the scalar reduction](CounterReturn.md), not a new independent reduction.

## Tape representation

A nearest-first binary ray x_0,x_1,... with eventual zeros is represented by x_0 and the run lengths of the edge bits e_i=x_i xor x_(i+1). The edge sequence is eventually zero; omit the infinite zero tail and store its finite prefix ending at the last edge 1. Store only its first edge bit and its positive, alternating run lengths. Empty edge list means the all-zero ray. This represents every finite-support ray uniquely, including arbitrary alternating and constant blocks.

Dropping k cells drops k edge bits and toggles the first cell by the parity of the removed 1-edges. Prepending a constant/alternating block of m cells adds m-1 internal equal/alternating edges and one boundary edge, merging equal adjacent edge types and dropping a zero-only final tail. Leading pair count from bit b is floor((l+1)/2) if the first edge type is 1 and the first run length is l; otherwise zero. The leading constant-run length is l+1 if the first edge type is 0, and 1 if it is 1. These formulas follow directly from the edge definition; they avoid any explicit tape allocation.

The implementation dstep is a direct translation of the exact source sweeps and local rules in H023.lean (d01, d11, d10, d00, e1, e000, e001, sweepRight, sweepLeft, sweepE, sweepD10). In particular the D0/E failed query is tested only after sweeping the maximal 01 prefix. Its duration includes that failed query; successful segment costs count ordinary moves. The E(z,k) inputs have even z>=2, even k>=4, so their initial e000 transition is always valid, even at z=2. Good-root recognition uses the exact finite words U and Z, not samples or hashes.

## Guarded affine skip theorem

A candidate repeated shape fixes the scan bit, first cell/edge bits of each ray, and the number of positive run lengths. Let x be the vector of the lengths at the earlier occurrence and d the observed difference to the next occurrence. The engine considers x(t)=x+t*d, t a nonnegative integer. It **does not** infer a valid loop merely from matching samples.

All length expressions along the candidate finite macro path are computed as affine functions a+b*t. At each comparison the exact integer prefix interval preserving the observed branch is intersected with the current interval. For example an observed A(t)>=0 with negative slope restricts t<=floor(A(0)/(-A')). Equality either holds identically or forces t=0; non-equality uses a conservative strict-sign interval. Parity and division by two are valid affinely when the slope is even; an odd slope forces t=0. Initial positive lengths and even deltas are also explicitly guarded. Thus every selected branch, normalized tape shape and macro cost is valid throughout the returned interval. The test for Good is run before each symbolic macro, so a first Good root cannot be silently skipped.

The final symbolic vector is required to have exactly the original discrete shape and equal x+(t+1)*d coefficient-by-coefficient. No halt may occur inside the path. Its successful primitive cost is affine c0+c1*t. The interval is [0,T], possibly unbounded. Inductively, after the already-executed t=0 path, it is safe to execute T more paths from x+d, reaching x+(T+1)d, with total additional cost

T*c0+c1*T*(T+1)/2.

If T is unbounded, the certified ray would yield a genuine infinite successful path, provided the initial state is authentic. Neither such a ray nor a blank-origin machine decision is asserted in the present experiment. A bounded skip uses exact BigInt arithmetic. The observed-repeat heuristic only proposes candidates; every accepted skip is guarded and checked. A certificate can be emitted with the old vector, period, delta, cost and guard bound, so it can be replayed without trusting the heuristic.

## Reproduction and achieved authentic gate

`node rle_return.js check` compares 2,000 deterministic prepared D configurations against the previous exact explicit-stack macro, all 58 direct-counter E gates through reset level s=3 with both accelerated and unaccelerated evaluators, the prepared halter E(714,1116), and the previously blocked authentic gate E(22454,25368) with accelerated and unaccelerated run-length evaluation.

The latter returns to root(U(20950,32068)) in exactly **2,475,453,521 successful moves** after 557,946 logical D macros (plus its initial E transition). With affine skips, only 12,906 loop iterations were executed, including 248 guarded jumps skipping 545,288 logical macros. It re-enters C(53015) after the even unary drain and terminal double entry. This extends the authentic scalar computation, but the new implementation is not yet a Lean certificate and no halt/nonhalt verdict follows.

The direct-counter gate s=5,h=370 still halts on query715682. Larger gate parameters may require too many *outer* guarded cycles, even though no bit-sized tape is constructed. The stronger [arbitrary-tail and recursive prefix method](PrefixReuse.md) now eliminates these outer-cycle bottlenecks, and the [periodic obstruction](../../results/2026-12-03-h023-periodic-safety-obstruction.md) gives an infinite modularly dense family of prepared halting counters. The remaining target is a decisive authentic halting/loop certificate. Do not equate physical evaluator iterations with primitive time.

Run `node rle_return.js trace 20`, `node rle_return.js gate 22454 25368 200000 cert`, or import the module. All test inputs and exact arithmetic are deterministic. Local Lean/Node shell remains unavailable (container ClientError); the JavaScript was executed in the connected runtime. No CI or kernel acceptance of this new evaluator is claimed.
