# Remaining Raw139 F0=0RC/A1=0RD child: recursive counter evaluator

Partial table `[7,13,11,24,14,21,3,16,12,11,9,17]`, missing B1. Distinct from the solved F0=1RE/B1=0RD child. **The ordinary nested carry mechanism is now formally derived; overflow/reinitialization remains open.** No verdict or parent Cover is asserted.

## Exact non-overflow evaluator

Let O=111, Z=001, Q=110101, D(W,R)=state D with left 101W and right R, and F(W,R)=state F with left 001W and right R. [ZeroRCRecursion.lean](ZeroRCRecursion.lean) proves an inductive relation E on bitwords. Its constructors are:

* E(O^(m+1) Z L, O Z^m O L), ordinary carry.
* Given four consecutive E edges from a to e, E(Qa,Qe).
* Given two consecutive E edges from a to c, E(O^(m+1) Q a, O Z^m Q c).

For **every** derivation E(a,b) and arbitrary untouched right tail R, there is a strictly positive exact run from D(a,R) to F(b,R). Moreover two consecutive E edges a→b→c imply a positive run F(a,[])→F(Qc,[]). The derivation accounts for all recursive calls, without finite-length assumptions. The proof uses explicit arbitrary-tail micro-transitions and the existing sweepL/sweepR lemmas; the push of O^m Q costs 9m+10, the ordinary carry costs 26+12m, and the nonempty saved-run pop costs 17+3m. The queue marker is 00 O^m 1100, so a zero-run frame performs four inner calls whereas a nonzero-run frame performs two and resets its remaining one-digits.

**Verification:** all five named theorem axiom reports (dPush, dCarry, fPopRun, eval_sound, boundary_eval) from local Lean 4.36.0-rc2 compilation contain only propext and Quot.sound. Local preflight used copied exact move0/step0/run0/sweep definitions and a direct decoder for the ten defined code values, since git clone failed DNS in the sandbox. This is a local copied-model check; the committed file imports ZeroRCScan and needs an original-source closure check.

## Authentic orbit and remaining obligation

The blank run reaches F(Q O Z O Z Z Z O S, []) at t=555, where S=110111. It next reaches F(Q Q O Z O Z O Z O S,[]) at t=989; then an overflow occurs. At t=3260,3862,6312,16154,55564 the outer queue lengths are 1,2,3,4,5 and the same inner delimiter prefix 111001111110101111 is present. At t=160081 a new internal queue appears. These are finite trace observations. The non-overflow grammar explains the factor-four growth of the inner iteration count. It deliberately does not evaluate an all-one run reaching S: the primitive changes to state F with left 10111 and a continuation stack, rather than the ordinary return. The next mathematical task is to derive the overflow protocol and a seed-specific closure relating the inner binary widths and queue lengths. Do not infer that E is total.

[ZeroRCScan.lean](ZeroRCScan.lean) also establishes the earlier arbitrary-length D queue scan (10k steps for k copies) and checks that the synthetic configuration F with left 001(110101)^3 111001 111111001001111110111 and empty right reaches the undefined transition by 1742 steps. This is a counterexample to unconstrained queue/digit product invariants, not a reachable halt from blank.
