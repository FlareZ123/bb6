# P110: unbounded scans and a finite-core growing cycle

Exact literal: `1RB0LF1RC0RB0RD0RF1LE0RD0LA---1LA1RE`. Sole F22 fine obligation after V17.

**All-completions nonhalting theorem, locally kernel-checked on Lean 4.36.0-rc2 with exact compiled repository closure artifact 16004701960 from accepted run 47690779195.** `BB6.Agent10F22P110Cycle.cover (B : Nat)` proves `Cover (WeightedBound B) parent` for arbitrary B. The root source audit and F22 receiving integration are separate pending gates. No global decrement yet.

## Exact mechanism

Use nearest-first words, P=101, Q=100, and `cfg n w = B(P^n,10w)`. A bounded finite-window interpreter refuses to read beyond specified cells; with sixteen explicit trailing blanks, a successful core step on w returning A at the same left marker checks its exact positive clock and output Q^g v plus trailing zeros. The arbitrary-tail theorem `runP_sound` preserves any P^n below that marker. Then pop n P blocks into Q blocks, perform the 3-step blank-end A-to-B return, and push n+g Q blocks back into P blocks. The resulting section is cfg(n+g,v) for **every** n. Trailing zero normalization is transported by the existing proved blank-padding relation, not assumed syntactically.

Blank entry in 11 primitive steps gives cfg(0,001). The kernel checks 290 normalized returns to cfg(221,c), where
`c=001000001001001000001001001000001010001001101001`.
It then checks 289 further normalized returns from (0,c) to (228,c). The generic shift lemma lifts this same computation to every n, so cfg(n,c) returns to cfg(n+228,c), with strictly positive time. Inductively the original blank computation has arbitrarily long known prefixes, avoiding the only hole E1. Every compatible completion is therefore nonhalting.

[Core transport and checked evaluator](F22P110Cycle.lean), [entry itinerary](F22P110EntryData.lean), [cycle itinerary](F22P110CycleData.lean), [final original-machine Cover](F22P110CycleProof.lean). Each itinerary is split into at most ten returns per kernel check and composed with a general checked join theorem. Both concrete checks, cycle growth, never, and cover print only propext, Classical.choice, Quot.sound. No native_decide.

## Earlier reductions and rejected abstractions

[F22P110MacroCore.lean](F22P110MacroCore.lean) supplies arbitrary-length B/D scan and transport laws, source-accepted 47690256662 and 47690619970; the return-progress closure passed 47690779195. The B call prefix classes are 1^k000, 1^k00 1^{j+1}0, 1^k010, 1^k0110, 1^k0111; only the last queries E1. All A returns have positive-time successors. Previous finite frame-stack, run-cap, and correlated-language abstractions produced spurious bad paths. They are unnecessary once the outer P/Q transport is factored from each exact core return. The finite core repetition is not a finite whole-tape cycle: the transport prefix grows by 228 blocks per period, and its arbitrary-length proof is essential.
