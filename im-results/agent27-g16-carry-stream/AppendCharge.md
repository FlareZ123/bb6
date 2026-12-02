# Exact affine power ray of one-group extensions (G16 mass words)

**Status:** exact paper theorem for the accepted grouped mass-word model, with direct BigInt differential checks. The exact centered append, hazard ray, and least-empty lemmas are kernel checked in shared source closure [46804141698](https://github.com/FlareZ123/bb6/actions/runs/46804141698). The full exponent simplification and exact source-row plateau in AppendRoot.lean passed separate source closure [46805835858](https://github.com/FlareZ123/bb6/actions/runs/46805835858). This is not a new unconditional G16 verdict or new numerical orbit frontier.

## The extension theorem

Use the [accepted source-facing mass-word reduction](../agent8-g16-stream/MassWordClosure.md). Write T(w) for the emitted word in `G16MassWords.run 0 0 w`; at every lift the state and trailing pending mass are discarded. A good word has first mass at least 5 and all later masses at least 6. Call it safe if no iterate has head 6. The accepted mass-descent theorem ensures a safe finite good word P becomes empty after finitely many lifts. Let D be its *least* empty depth, P_j=T^j(P), and

    (x_j,b_j,P_(j+1)) = run(0,0,P_j),
    c_j = x_j+2b_j,
    A(P) = sum_(j=0..D-1) 2^j c_j.

Take c_j=0 for j>=D. For any appended mass u>=6 put B=u-2+A(P)>0.

**Exact classification.** The longer word P++[u] hits first-six iff B is a power of two. In that case, writing B=2^m, its *first* hit depth is m-2. Otherwise, writing m=v2(B), its exact first empty depth is max(D,m+1). The shorter prefix's complete profile need be evaluated only once, regardless of how many possible append values are queried.

### Proof

The source grouped step with prior state x and incoming mass v has parity e=(x+v) mod 2. If e=0, its output state y=(x+v-2)/2, emitted active mass y+2, and the previous pending mass b joins that emission. If e=1, no new output group is emitted. By the source `run_append` equality, appending one input v to any word therefore either leaves its emitted word identical or adds exactly one final group. Once the two lifted words coalesce, all later lifts agree.

Center the extra group's mass at a=v-2. The even test is (a+x+2b) mod 2=0, and the centered new group is a'=(a+x+2b)/2. The odd case coalesces. Thus, until coalescence, the longer word at depth j is P_j followed by exactly one group of centered mass a_j. For j>=0:

    2^j a_j = (u-2) + sum_(i<j) 2^i c_i.

The right side is congruent to B modulo 2^j; later summands of A are divisible by 2^j. Induction now shows that the extra group survives through depth j **iff** 2^j divides B, with precisely the centered value above. This derivation uses the exact grouped step and no stochastic argument. It generalizes the accepted one-layer append edit to an entire affine chain.

Before depth D the shorter word is nonempty, so the longer word has the same safe head. The accepted `run_virgin_good` theorem preserves goodness through these lifts. If v2(B)<D, the appended group coalesces before or at D, so the longer word becomes empty first at D. If v2(B)>=D, at depth D the longer word is the singleton [2+B/2^D], a good singleton. Subsequent lifts halve its centered mass while it is even; once the centered mass is odd and >=3 it emits no groups. A first-six appears precisely when that centered mass reaches 4, i.e. iff B/2^D is a power of two.

It remains to exclude the possibility that B itself is a power of two but fails the condition v2(B)>=D. For D>0, the last nonempty safe good P_(D-1) has final state x_(D-1)>=3 by the accepted `virgin_final_pos` lemma. Consequently A>=3*2^(D-1) and B>2^(D-1). A power B therefore has exponent m>=D. At depth D the singleton's centered mass is >=3 by goodness, so a power has m>=D+2. For D=0, B=u-2>=4 already. Hence the stated power test is unconditional on the exponent once P is safe, and the first hit depth is m-2. If B is not a power and survives D, its odd part is >=3, so extinction occurs precisely at depth m+1. This proves both formulas.

## Consequences that remove an unbounded extension quantifier

The set of *all* hazardous next masses is exactly

    { 2^m + 2 - A(P) : m >= D+2 and 2^m + 2 - A(P) >= 6 }.

It is infinite, with successive gaps 2^m, and has natural density zero. Every hazardous append lies in the single residue class 2-A(P) modulo 2^(D+2). Thus every mass outside that class is proved safe **at all later depths**, not merely through a bounded test. An interval whose width is strictly less than 2^(D+2) contains at most one bad append. For any safe prefix P, choosing a sufficiently large exponent gives a bad one-group extension with exactly prescribed first-hit depth; choosing its neighbor gives a safe one. In particular no certificate based solely on a finite good prefix can prove safety of *all* arbitrary good continuations. This statement does not preclude a proof for the specific constant-64 continuation.

For the authentic root P_k=[25,18,75]++64^k, P_0 is safe: its iterates are [28,46], [15], []. Assuming P_k safe, the next root prefix is safe iff A(P_k)+62 is not a power of two. Combined with `global_safe_iff_first_six`, this is an exact inductive criterion for the sixteen G16 literals. It is not a proof of the required universal avoidance. The known source positional weighted-power gate is a related formulation; the new theorem concerns arbitrary grouped finite prefixes, exact bad-append sets and exact first-hit/empty depths.

## Certificate and search implications

The compressed transfer evaluators of Agent8 already return final state x and pending b per lift. Accumulating one scalar A alongside those transfers yields a certificate that simultaneously classifies **every** possible one-group extension once the shorter word's safe extinction is certified. No second compressed word, no new direct orbit search, and no separate singleton-chain proof is necessary to compute the arithmetic answer. It is a useful exact counterexample generator for proposed abstractions that forget a low prefix charge: synthesize u=2^m+2-A(P) and compare with its safe neighbor. A compact scalar alone is not an update state; the local rows (x_j,b_j) still matter for the next prefix.

The supplied `append-charge.cjs` implements the profile, exact extension decision and direct oracle. It also contains an independent incremental row updater, not a new long-run search. The tool-runtime differential check before committing compared 215,670 extension decisions of 2,054 safe prefixes against direct lifting (1,820 actual hits; 176,533 coalescences before extinction, 39,137 surviving extensions). The first 256 root-prefix extensions were checked separately for consistency, not for frontier advancement. The committed script also passed all 256 incremental root-profile comparisons and 32 large adversarial hit/safe-neighbor comparisons. Local shell/Python tools returned ClientError before execution, so Lean compilation is not claimed locally.

Reproduce: `node im-results/agent27-g16-carry-stream/append-charge.cjs`. Formal candidate `AppendCharge.lean` imports the exact G16MassFinite source closure and establishes the centered append and aggregate divisibility equations; AppendHazard.lean formalizes the exact ray and least extinction existence (successful closure 46804141698). AppendRoot.lean formalizes removal of the side condition on the power exponent and the exact source-clock plateau; its new closure passed 46805835858. The explicit empty-depth formula is still paper-level.

**Next mathematical target:** exploit correlations among the authentic profile charges (not just a finite extension sample or the already-known power-gate equivalence) to exclude A(P_k)+62 from powers for all k, or find a genuine hit. No Cover or global BB(6) decrement is asserted.
