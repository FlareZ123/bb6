# F368 nested-marker obstruction and dyadic return search

Agent 22, 2026-11-29. Partial progress on retained Raw0 F368; no blank-start decision.

## Unbounded exact theorem

Physical nearest-first blocks: U=010101, V=010001, B=01010001 (aa b), C=01011 (aa c), raw right buffers X=101011, Y=011101. For arbitrary U/V block words w,v and arbitrary unread left/right tails l,r, a clean D boundary with left tape B w C v C l hits D1. `F368.NestedFatal.BCC_fatal` in `F368NestedFatal.lean` (8f77b242a51a1dc6fb85bc6ba01bc595cf551a15) proves this without any bound on w,v. B creates an extra a; the extra-a scan converts arbitrary blocks to Y buffers; extra a plus C leaves a physical marker. The marked scanner preserves the marker through arbitrary U/V words. V flushes k raw X blocks to Y at cost 24+16k. A marker followed by C is fatal in nine primitive steps.

The independent theorem `pendingB_embed` proves: if D(l,r) returns to A(l',r) in n steps for every r, then D(V B l,r) returns to A(U B l',r) in 56+n+14 steps. This is Dcarry(3), the inner return, then Aemit.

Both passed Lean 4.36.0-rc2 against a verbatim relevant declaration slice of the existing F368 source; only propext and Quot.sound. Remote blob dbcb624bb94f00331da2b3674544c43a4dbb3b5e matches the checked local file. Shared full source-closure audit dispatched.

## Authentic inner state and prepared counterexample

Independent original-table C++ replay (`f368_prepared_replay.cpp`, b6280aa25065a54142f44364e041071140974f85) reaches A at head +4666 after 294,875,872 ordinary transitions from blank. Its left tape has 4479 U/V blocks then C V^6 C aa and blank. This authentic two-marker suffix does not itself halt.

Prepare state A, right blank, left coefficient word of P=(1+z)^4666 (leading sentinel omitted), then aa and blank. Pending phase emits U and updates P to zP/(1+z). Exactly 4666 pending phases take P to z^4666, with nested B embedding evolving the enclosed blank-start return orbit once per round. The next clean phase exposes B w C V^6 C aa; BCC_fatal applies. Independent direct primitive replay confirms D1 after 1,193,577,562 ordinary transitions, head -50,258. This is a prepared-state runtime, not blank-start runtime.

Consequently a suffix-only safety invariant initialized with aa and admitting both phase inputs unconditionally cannot be inductive: 1^4666 0 is a concrete counterexample. The polynomial/suffix correlation must be retained.

## Exact dyadic accelerator

`f368_dyadic.py` (b85d47a00f5cec7a149d9c841136d1686322eb9a) uses the exact polynomial scan and finite physical suffix evaluation by the proved A/D macros. It refuses A reads crossing the unknown right tail. Write P=R+X^n H, X=1+z, n=2^k. Existing polyAdvance_perturb proves the n-step computation on R has identical phases, suffixes and exponents; restore z^E H at the endpoint. Apply recursively at dyadic nodes to avoid quadratic work on the growing polynomial. Partial failure after j steps restores z^E X^(n-j)H.

Local tests: 110 seeded comparisons against direct polynomial evaluation for lengths 1..1024; 2^20 authentic blank returns in ~1.2 s, degree 1,009,708, suffix b aa, phase hash b3a7a2b7690973e7, exponent 2,058,284, maximum pending streak 18, maximum suffix length 104. These are finite computational observations, not an unbounded certificate.

Reproduce:
```sh
python f368_dyadic.py --test
python f368_dyadic.py --witness
python f368_dyadic.py 20
g++ -O3 -std=c++17 f368_prepared_replay.cpp -o replay
./replay
```

Next: X-adic cylinder analysis retaining prefix/suffix correlation. At aa boundaries valuation 4666 suffices for a halt; whether the genuine blank trajectory reaches that valuation or another fatal itinerary remains open. No parent-cover or global count reduction.


## Source-linked valuation-cylinder theorem (second-stage result)

- `F368PhaseCylinder.lean` (d9925767935820cbce05e66b3e91e70a3537b596): arbitrary suffix rule T. `phase_flip_at` changes only the next phase by toggling X^n after n successful phases. `phase_cylinder_unique` and `phase_cylinder_sound` prove that two prefixes with n observed phases (first n-1 successful) have identical phase histories iff their difference is divisible by X^n. `realize_failure_nonzero` constructs a nonzero prepared polynomial for every admitted finite suffix path ending in failure. This is an exact obstruction to phase-only abstraction, not a claim of arbitrary phase histories from the fixed blank root.
- `F368ValuationHazard.lean` (60fc8c9403c9bfd04768b4c5067e576ec8eedbc3): source-level `pendingAA_round`, `pendingB_round`, `lift_path`, `clean_fatal`, and `valuation_hazard`. From A with AA suffix and prefix P=X^(k+1)H, H(1)=1, the next k+1 pending rounds instantiate the enclosed inner orbit and leave code z^(k+1)H. If the inner orbit reaches a two-C-marker suffix after k further arbitrary-tail returns from AA, the subsequent clean round necessarily halts. All lengths and H are universally quantified.
- `F368TraceChecker.lean` (6886d493be3061245f4cdfdd08294db961f775d3) and `f368_witness_gen.py` (fa34bf45b8122ae1e1fbab0064c72eec7d4683a3) close the finite hypothesis without replaying 294M primitive steps. Each of 80 suffix rules is kernel-proved via rfl for arbitrary right tail; the quotient certificate verifies mulX(Q)=P or zP+1 and reconstructs next prefix. The 4665 transitions from AA are checked in 146 chunks of at most 32 using Lean decide, then source-level InnerPath proofs are composed.
- Generated `F368MarkerWitness.lean` includes the unconditional `marker_witness` and `valuation4666_halts`: for all block words w and polynomials H of odd coefficient parity, if polyWord(w)=X^4666 H then A(word(w,AA),blank) halts. This is an entire infinite prepared-state family, not just the special C++ witness H=1. The proof was actually kernel-checked locally, no sorry or native_decide, axioms propext, Classical.choice, Quot.sound. Local source-closure compilation used verbatim relevant existing definitions/proofs, plus DRunCarry specialized directly to the already proved Dcarry 2. Original full repository closure workflow for NestedFatal remained queued (run 46269616042); full remote validation of the new closure is not yet complete. Generator emits 2.8 MB proof on demand rather than committing the generated data. To reproduce, run python f368_witness_gen.py in this directory, compile the original Lean imports and generated file with Lean 4.36.0-rc2, inspect both #print axioms results.

Exact return exploration extended to 58,720,256 blank-root returns: degree 56,534,028, exponent 115,254,284, hash 8aae741a214005f8, max pending streak 28, max physical suffix length 160, no failure. A separate 2^23 search for suffixes s whose wrapped B+s clean scan is fatal found two distinct suffixes, first at returns 4666 and 2726757. The latter is C V^12 C b aa (see raw suffix below); the first is now formally closed as a prepared valuation hazard. The second observation is computational and was not independently kernel-certified.
```
01011010001010001010001010001010001010001010001010001010001010001010001010001010110100010101
```

The next direct objective is to prove avoidance or occurrence of the fatal phase cylinders on the actual P=1, empty-suffix trajectory. No BB(6) exact-value proof, no blank-start F368 resolution, and no roster decrement follows merely from these prepared-state results.

Final finite computation checkpoint: 109,051,904 exact blank-root returns, polynomial degree 104,992,658, exponent 214,044,562, suffix 010100010101, phase hash aaf0c9f9a5f36949, max pending streak 28, max suffix length 160, no failure. Coefficient bytes (little-endian, no padding) SHA256 6e157a6db0ee7af058363d7d72fe6e8e2d9915b3eaf783d3553457dc0be60555. Reproduce by 13 consecutive dyadic chunks of size 2^23 using Search.advance from P=1 and empty suffix. This is finite computational evidence only.

Latest endpoint (supersedes prior finite endpoint): 125,829,120 exact blank-root returns (15 chunks of 2^23), degree 121,146,007, exponent 246,975,127, suffix 010100010100010101, phase hash 86458c4d84c76560, SHA256 of coefficient bytes 41747b8b080a84fee5d39946bc38cbbd12574a49e02fef0c1ff314144b66c962, max pending streak 28, max suffix 160. No failure.
