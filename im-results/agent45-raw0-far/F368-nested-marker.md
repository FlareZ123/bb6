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
