## Current theorem frontier: blank halt implies one of four explicit obstructions (6 Dec 2026)

**H013 is not yet resolved.** The new source-faithful theorem `blank_halt_credit_boundary` in [H013CreditBoundary.lean](H013CreditBoundary.lean) reduces every possible blank-tape halt to a finite prefix reaching one of four terminal control/credit boundaries. Its 432-step startup is checked by kernel reduction on the original raw binary transition function. The proof uses strong induction on the primitive remaining halt clock, not a bound on pending tokens; it covers arbitrary nested recovery.

- C0 with the closing continuation and positive budget.
- E with the closing continuation and budget exactly 1.
- Dormant F with local capacity 1 and root-shadow budget 1.
- Odd dormant F with dyadic local capacity >1 and root-shadow budget smaller than local capacity.

These are sufficient obstructions to the present invariant, **not claims of halting or actual reachability**. The first three may require a richer root language. For the fourth, determine whether stronger odd transient resource arithmetic or actual token order prevents it. Excluding the four from the authenticated orbit, or proving their safe continuation into an enlarged region, would decide H013. No Cover obligation is discharged yet.

The key new credit theorem is [H013CreditProgress.lean](H013CreditProgress.lean), supported by CreditArithmetic, CreditCreation and CreditStable. It exactly conserves tokenReserve of a shadow credit c as a recovery activates a dormant register and releases more tokens. The latent budget B and dyadic local capacity q obey 2c ≤ B+1 and q>1 implies c+q≤B. E/F2 creation has the necessary two-credit margin, obtained via the sharpened padding bounds. [H013ShadowRoot.lean](H013ShadowRoot.lean) uses the entire latent activation resource for even C0 resets and ceil(B/2) for odd E resets; reserve through the outer frames yields the root shadow. Ordinary A4 service halves local capacity and shadow together. At the close the exact shadow threshold is 2*ceil(q/2). This strengthens the older dormant-root theorem so every activation reenters the credit region. Both new modules passed the local Lean 4.36.0-rc2 kernel against exact previously accepted imports, with only propext, Classical.choice and Quot.sound. The preceding credit commit 0213341644fee213c773d1dbf8f46bdedf648803 passed CI run [47678248308](https://github.com/FlareZ123/bb6/actions/runs/47678248308); the new boundary modules are added to the same manually dispatched gate.

**Necessary negative result:** [H013BoundaryWitnesses.lean](H013BoundaryWitnesses.lean) certifies an actual source path from a recognized stable root to each of the four obstruction types, respectively 53, 600, 466 and 362 primitive steps (17, 202, 153 and 120 macro transitions). All four roots satisfy ReserveInvariant. These are counterexamples to excluding all four boundaries solely from arbitrary ReserveInvariant roots, not counterexamples to H013 nonhalting or reachability claims from blank. The C0 example requires no pass frames; the three other examples use pass frames. Future work should restrict actual root/token languages or extend the region with exact continuations from these cases. Finite replay soundness is proved and witness equalities are checked by kernel decide, not native_decide.

The remaining analysis below is historical development, not the current frontier. Positive conservative reserve alone cannot eliminate the terminal cases. Hypothetical typed reset stacks with positive reserve can end at E or dormant with budget 1; for instance a C0 reset of width 3 followed by second,pass yields E with budget 1. Do not equate such abstract examples to reachability from blank. The sampled authentic typed orbit (roughly 1500 epochs; not a certificate) typically ends recovery in F after the early transient episode. A rigorous token-order invariant is still needed. Do not retread the already proved arbitrary-depth ordinary and recovery service machinery.

# H013 typed recovery and root-closing analysis

## Current theorem frontier (6 December 2026)

The source gate [47673918501](https://github.com/FlareZ123/bb6/actions/runs/47673918501), commit c8e1010a68fcf54f5c9d8856eb9e2c98fd55dc7a, accepted the complete existing typed recovery, including `recovery_progress`. Artifact 15997578541 (SHA-256 641bd6d6ccb09e627f9ff9568b0fddc09445687ca00070c31ae1dc3aeb1a3481) was recovered and used as exact imports for the following local Lean 4.36.0-rc2 checks. This is not a blank-orbit certificate and no Cover hypothesis is discharged.

- `H013DyadicBudget.lean`: for arbitrary positive local size q and latent budget B, after log2(q) ordinary halvings the remaining local size is one and reserve is positive iff B >= 2^floor(log2 q). Closing a dormant F frontier without ordinary service gives the exact threshold 2*dyadicFloor(ceil(q/2)), which doubles the ordinary threshold only when q is one below the next power of two.
- `H013RecoveryPower.lean`: strengthens the actual positive-clock recovery step, not just an isolated arithmetic model. Every E/F2-created dormant register begins with a dyadic local capacity, and nonfirst restoration and safe first-child service preserve this; a first-child activation returns to a stable shape. `recovery_progress_powered` supplies the exact source path, valid powered shape and nondecreasing total conservative token reserve. Hence on these dormant shapes the closing threshold is q if q>1, and 2 if q=1. The proof does not give the requisite latent domination at all terminal recovery frontiers.
- `H013RootClose.lean`: exact clock 13/16/13 for F/F2/E closing by [1,1,2,1]. Stable F and F2 both reenter ReserveInvariant for positive recovery budget. E creates a width-one bare dormant root and reenters DormantRootInvariant if its stable budget is at least two. The actual C0 closing continuation and the missing dormant/E resource margins remain to be handled.

The new modules passed the local Lean kernel against the source-gated imports, with only propext, Classical.choice and Quot.sound. Repository gate is included in the existing manual h013-exception target; new CI acceptance is pending. The historical derivations below are retained for reproducibility; their dated pending statuses are superseded by the full successful source gate above.

## Earlier derivations and evidence

## Structural reserve (current verified progress)

The preceding exact-source CI run [47548740656](https://github.com/FlareZ123/bb6/actions/runs/47548740656), at `c62cb3e69d905f8a909a3aae2ccb2defba49c44c`, accepted H013Reserve, H013RecoveryBudget and H013Transient. Its artifact 15944243968 (SHA-256 `3c07b83911cc86b653b1169a2ff83c63e71c7a567ef4710ecd7e8d35207f0984`) contains exact original imports. The structural reserve is obtained by processing the frame kinds from the bottom out, applying counter/sealed n: 2^n(s−1), double: floor(s/2), pass: s−1. For a positive reserve at a power-of-two bottom, doubling the bottom size adds exactly the zero-phase nominal capacity. The existing ReserveInvariant is preserved by every ordinary A pair. This alone is not a blank-orbit invariant through exceptional carries.

New `H013ReserveBridge.lean`: writing H(S)=ceil(S/2), each C0-staying recovery token t satisfies reserve(kind(t),H(S)) ≤ H(size(t,S)). Thus the whole mixed C0 prefix, first-child bridge through F2, and arbitrary F suffix admit a single sufficient reserve bound. `C0_mixed_recover_of_reserve` proves a source-faithful Feed path to an ordinary F network with even bottom and final size at least that positive reserve. The theorem covers arbitrary counter widths, arbitrary prefix/suffix lengths, both sealed and ordinary counters, and C0-staying second-child tokens. It does not cover C0 pass or F2 sealed/pass transients or prove exceptional preservation of ReserveInvariant. Lean 4.36.0-rc2 accepted this module locally against the recovered exact imports, with only standard axioms (propext, Quot.sound, and Classical.choice where applicable). New CI module included in the existing manual h013-exception target; not yet a new CI-accepted result. Next: compose with exact exceptional descent and extend to transient states, not enumerate more finite prefixes.


**Actual recurrent invariant, locally kernel-checked:** `H013FreshReserve.lean` separates the structural half-bottom reserve `freshReserve` from the exact phase-sensitive size. Mixed C0 recovery preserves the old token reserve at half-bottom width even when sealed recovery pads a C layer or enlarges the far bottom. First-child C0 exit preserves the frame kinds, and its F2 bridge installs a frame with no smaller structural reserve than the old token. Ordinary F suffix recovery has exact kind-list reversal and hence exact structural reserve. Together `C0_mixed_recover_fresh` proves both capacity and structural reserve after recovery. `reserve_A_exception_mixed` composes the actual exceptional descent, complete Feed, A closing suffix and extra doubler. Under the mixed-token shape (explicit hypothesis on the actual descent), ReserveInvariant is preserved and the true bottom strictly grows. No independent post-recovery size or reserve hypothesis remains. All four printed theorem profiles accepted by local Lean against exact prior CI imports. This is a genuine inductive recurrence for the stated subgrammar, **not** global closure, because actual descents can contain C0 pass / F2 seal or pass transients, and may finish in a non-F frontier. Strictly more pessimistic double reserve (s−1)/2 would fail at genuine late roots with original reserve 1; keep the proved original reserve. Next: generalize service grammar for nested temporary markers; prove closure of the remaining branches, not more finite orbit enumeration.

Status: recovery chain and four-frame network accepted by exact-import CI; no Cover discharge.
The local Lean 4.36.0-rc2 proof-body preflight used explicit signature-only
stubs for the already accepted imported definitions/lemmas. The committed
module imports actual H013Recovery; it contains no sorry or new axioms.

Let a C layer of width n and phase x be bitsL(x) ++ [0,1]. For r C
normalizations it requests 2q deeper C normalizations, q=floor((x+r)/2^n),
and leaves phase (x+r) mod 2^n. Its local exact clock satisfies
K+10*pop(out)=15*r+2*q+10*pop(in)+tail clock. This includes width zero.
CRecoveryUpdate and cChain_range compose any number of such layers
and cChain_binary_range handles the bottom if the demanded C calls fit.

After an even-bottom overflow the bottom is all 4, i.e. value zero at
expanded width W. Every pending even-ones token (11)^(j+1)0 installs a
zero-valued C layer of width j, after two C normalizations of the existing
network. If t such tokens precede the first 12, their entire execution is
safe at W>=t+1, and including 12 is safe at W>=t+2. The resulting mode is
respectively C0 or F2, with a precise chain of t layers and a bottom value
at most 2^(t+1)-2 or 2^(t+2)-2. Arbitrary token widths, including zero,
are allowed. This is a sufficient uniform bound, not a necessity or an
all-time invariant. It follows because each layer at most doubles the
number of downstream requests. The cumulative bound with initial depth d
is recoveryBudget(d,t)=2^(d+t+1)-2^(d+1).

Next: F2/ordinary-F continuation and its interaction with the actual
pending-token grammar; prove enough capacity at authentic exceptional
entries. The full pending stack may contain several 12 tokens, and the
arithmetic capacity hypotheses above are not yet a global orbit invariant.

## Sealed F counters (exact-import gate 47506979003 PASS)

The `H013Seal.lean` extension is needed for post-overflow words: the highest bit is encoded as `5` (zero) or `01` (one); the other high bits retain the ordinary encoding, with fixed low zero and initial `1`. Width zero is `15`. Each of r F calls advances phase by one and wraps q times, requesting exactly q F calls from the suffix. Exact clock potential: K+10 pop(out)+15 q = 43 r+10 pop(in)+tail clock. Ordinary counter wrap correction was 11; sealed correction is 15. `101` is a unit-demand F->F pass of cost 28 per request. Local signature-stub preflight succeeded, four elementary context proofs now passed the exact-import gate. No global closure claimed.

## Unified extended network (exact-import gate 47507319143 PASS)

`H013Extended.lean` combines the ordinary and sealed counter, doubler, and unit-demand pass. Demand is exactly the existing dyadic staircase after forgetting the pass and projecting the seal to an ordinary counter. Execution and clock include the encoding-specific wrap corrections, with arbitrary interleavings. `ExtendedUpdate.capacity_sub` proves the exact remaining capacity is debited by the number of requests already performed, not merely bounded; `A_extended_to_exception` gives the maximal ordinary A prefix and identifies the next exceptional pair. Local signature preflight and full actual import gate passed.

## Full extended exceptional descent (exact-import gate 47507860236 PASS)

`H013ExtendedDescent.lean` proves the exact path to the freshly enlarged all-zero even bottom under an unsafe one-request condition. It returns a structurally matched reverse token list: ordinary counter n -> 1^(2n+4)0; sealed counter n -> 2 1^(2n+2)0; doubler -> 12 or 110 depending on which child is exceptional; pass -> 212. No assumption of tail oracle termination is made: the ordinary child is discharged by the verified range and the exceptional branch is followed recursively. `ExtendedUpdate.same_kind` preserves structural frame kinds and widths. Local Lean signature preflight and full actual import gate passed. Remaining obligation is token recovery and recurrent global capacity, not descent.

## Arbitrary F-recovery suffix (exact-import gate 47508319257 PASS)

`H013FRecovery.lean`: once the frontier is F with an extended network, all remaining tokens reduce to an exact positive capacity ledger. Let s = safeLimit+1. A counter/sealed n restores zero-phase frame and sends s -> 2^n*s; pass preserves s; second doubler sends s -> ceil(s/2); first doubler performs one genuine F normalization then prepends a doubler and sends s -> floor(s/2). The computed final budget being positive suffices for arbitrary stack length, with exact Feed path, same bottom width/parity and exact final capacity. Zero is absorbing, so no intermediate first call can run beyond capacity. F2+ones also installs a sealed counter, F2+12 installs a pass. Local Lean preflight and full actual import gate passed. This leaves C0-prefix recovery, F2+seal/pass and E/transient wrapper cases and a global invariant.

## Exact C/F capacity interface (exact-import gate 47509647863 PASS)

`H013CLift.lean` identifies an even C-chain layer of width zero with a doubler and positive width with an ordinary F counter of one smaller width. `cLift_word`, `cLift_demand`, and `CRecoveryUpdate.lift_even` establish literal word equality, exact doubled demand, and exact phase updates. `cLift_advance` debits r units of lifted F capacity for 2r C calls. `C0_recover_prefix` proves the arbitrary ordinary/second-doubler prefix in C0, using exact size transformations s -> 2^n*(s-1) or floor(s/2), rather than a crude depth bound. `C0_recover_first_lift` consumes one capacity unit and exposes F2 over the lifted network. Local Lean preflight and full source gate passed. This removes the previously missing exact C/F interface. Remaining C0 S/T and F2 S/T transitions require additional closure cases.

## Composed exceptional recovery (exact-import gate 47509647863 PASS)
`H013RecoveryBridge.lean` joins a C0 ordinary/second-doubler prefix, first-doubler exit to F2, one F2 bridge (ordinary counter or first/second doubler), and arbitrary four-frame F suffix. The only remaining hypotheses for this subgrammar are two exact scalar capacity tests. The CLift actual-source gate caught two simplifications of Bool.toNat differing from the local stub; fixed explicitly in this commit. Full gate passed.

## Exploratory orbit / inductive target
A local prototype of h013_extended_orbit.py followed the orbit through A-index 1264 and bottom width 132 (119 selected width-growth events, initial selected width 13). Write the A word as 4(10)^a P core, with P empty or [1] and core a parsed extended network. For even bottom width w, define m=w-1+sum(O/S widths)-number of D frames, b=a-len(P), s=exact safe capacity+1. In all 119 selected events before width growth m=b; after growth m-b was 2 (39), 4 (44), 6 (33), or 8 (3), with 0<=2^m-s<2^b in all 119. This suggests an epoch invariant but does NOT prove it; parser greediness and finite sample are limitations. The checked-in standalone accelerator is a cleaned variant of the local prototype, not a Lean certificate. It skips arbitrarily long ordinary sweeps using exact integer arithmetic, descends the exceptional call, then normalizes its token stack recursively. Its local context fallback is exploratory. Counterexample to unrestricted extended grammar safety: D left 10140144014, empty pending input, halts at F0 after 514 primitive nonhalting transitions (not claimed blank-root reachable). The next goal is to prove all exceptional recovery branches including C0 sealed/pass and F2 sealed/pass transients and then establish the scalar epoch invariant.

Independent primitive-tape simulation confirmed the exploratory grammar counterexample, ending in raw (F,185545104077,0) after 514 nonhalting steps. Added direct kernel-decision theorem `extended_grammar_unsafe` to RecoveryBridge; source accepted.

Actual-source run 47509499681 elaborated cLift_word/demand, lift_even, cLift_advance, C0_recover_prefix, C0_recover_first_lift, F2_recover_bridge, C0_recover_to_F and extended_grammar_unsafe with only standard axioms. The aggregate failed solely due to the doc comment before set_option; changed it to an ordinary comment. Final rerun requested.

## Mixed C0 recovery (exact-import gate 47514848914 PASS)

`H013RecoveryMixed.lean` fills the four remaining elementary token branches. Under two successful C-tail normalizations L→M, C0 + sealed(n) returns C0 with 4^(n+2)++M (overhead 18+6n), and C0 + pass returns E with 14++M (overhead 19). F2 + sealed(n) returns F with 1 4^(n+1) 2++L (13+6n); F2 + pass returns F with 1002++L (23). These last two are transient binary blocks, not ordinary F-radix counters.

The exact individual-C-call capacity S is 2^w-x at the bottom, and p*ceil(S_tail/2)-x at a C layer of radix p and phase x. `cSize_iff` characterizes all feasible call counts, `CRecoveryUpdate.size_sub` proves exact debit, and `cPad_size` proves that prepending n zero bits multiplies capacity by 2^n even when the first layer has width zero. Mixed C0 prefix recovery is now a single arithmetic ledger: for S>2, counter(n) maps S to 2^(n+1)*floor((S-1)/2); second maps S to floor((S-1)/2); sealed(n) maps S to 2^(n+2)*(S-2). Otherwise the sufficient ordinary branch has budget zero. `C0_recover_mixed` proves the entire mixed prefix when its final budget is positive, with an exact Feed path. The proof does not claim failure of this budget implies halting. A strengthened parity-preserving version also elaborated in run 47515680476 before a downstream proof error.

The next module `H013RecoveryBudget.lean` inverts these transformations, preserving the rounding at the C/F interface, and composes mixed prefix → first → ordinary F2 bridge → F suffix. At writing, full source gate for that module remains pending. `H013TransientDescent.lean` and `H013Transient.lean` are source candidates: arbitrary-suffix either-parity descent and explicit wrap laws for temporary delimiter 1 or 2. They are necessary because the real finite orbit contains C0+pass and F2+sealed cases; do not extend the ordinary F-only theorem by assuming those branches absent.


## 2026-12-06 — arbitrary stable and dormant recovery

Normal mode RNG 6; claim e1bb2445fecbc1b74172e569df1b403df6924a95 at 15:08:19.915Z. Continued H013, not a new machine. No Cover decrement or BB(6) exact claim.

Mathematical advance: the older C0 mixed-prefix / F2 ordinary-bridge / F-suffix restriction is replaced by a typed recovery calculus with arbitrary stable O/S/D/pass frames and a single deferred activation. The following modules are in the same directory:
- H013HalfService: extended_half_once and C0_extended_first give a two-C realization of stable F service, over arbitrary mixed-radix frames.
- H013TransientActivation: activation_saturated and extended_activation handle bare, 1, 2 delimiters at every positive width and both low-bit parities. The tail demand is one for bare/1 and zero for 2. At even saturation the new frontier is C0; at odd saturation E. Internal pending tokens have exactly the original outer kinds in reverse.
- H013HalfPadding: pad_word, pad_size_ge, pad_fresh_ge. Padding n+1 low zero digits increases actual and structural capacity by at least 2^n; handles empty suffix, O/S, D and pass.
- H013StableRecovery: C0_extended_token handles every token on arbitrary stable frames; the pass enters E and the first child enters F2. Both size and fresh reserve lower bounds hold, bottom length nondecreasing and parity even.
- H013DormantBudget: local phase service and latent activation capacity are separate. futureSize = actual(frame, suffixSize - demand), futureFresh = reserve(frame.kind,suffixFresh), budget = min. dormant_ordinary preserves latent budget; dormant_activate_budget gives exact reverse-token reserve after activation.
- H013DormantCreation: all E tokens and the two exceptional F2 tokens create one DormantSpec over stable suffix; token reserve lower bound pays for the deferred activation.
- H013RecoveryStep: stable_recovery_step / dormant_nonfirst_step generalize token recovery. H013RecoveryProgress: nested first-child requests may release additional tokens; a positive conservative token reserve suffices for a macro successor with no assumption that recovery terminates. Strict positive clock is essential for induction on a putative halt time, not pending stack length.
- H013DormantRoot: ordinary A4 on a dormant word halves localSize and latentBudget together; saturated root enters stable recovery. Conditional invariant localSize <= latentBudget. A stable saturated root also enters the unified recovery grammar (no token-kind restriction).

**Verification:** exact-source Lean CI 47670443176 reached DormantBudget after accepting all preceding modules. 47670949705 reached RecoveryStep after accepting DormantBudget and DormantCreation. 47671184087 reached RecoveryProgress after accepting RecoveryStep; errors were three proof elaboration/association goals. 47671393418 accepted dormant_A_activate and dormant_close_budget_iff (standard axioms only) but failed ordinary root word association, repaired at 41cf6b99. Final gate status is recorded separately below. No explicit sorry in source; never treat failed declaration or aggregate CI failure as proof. Pinned Lean 4.36.0-rc2; repo DNS unavailable locally so connector+CI used.

**Remaining actual gap:** after the pending stack is empty, the A closing suffix [1,1,2,1] must yield a root satisfying a maintained invariant, including C0/E/F2 alternatives. Stable F close already has fresh_close_invariant. Dormant F close prepends a doubler without consuming local service, so q' = ceil(q/2), B' = floor(B/2). The exact sufficient and necessary domination premise is B >= 2*ceil(q/2), not merely B>0 or even B>=q. In particular q=B=1 fails. Ordinary A4 halving preserves domination; saturation transfers positive token reserve. Need a stronger reachable-state margin or different resource, not arbitrary reply-word overapproximation. E close creates bare dormant even width 1 and needs tail reserves; F2 close prepends sealed0; C0 close can leave A0 after two full half-services, and needs its own root treatment. Do not claim global closure. A diagnostic parser found no violation among 2 dormant snapshots in 220 epochs, but parser ambiguity and tiny sample preclude proof. Prior arbitrary-reply abstraction can actually reach the undefined F0 leaf; do not infer safety from a coarse syntactic grammar. Keep work in im-results until complete nonhalting certificate, connect to authenticated blank root and Cover.

Final source-gate evidence: CI 47672042683 on 18d49b5 accepted H013DormantRoot (all five declarations) and H013RecoveryStep; H013RecoveryProgress.dormant_first_progress accepted with standard axioms only. General positive-clock recovery_progress failed solely because decide rejects free variables in the reducible right_length lemma. Replaced decide by explicit simp in the final checkpoint; aggregate gate must be rerun before treating this last theorem as accepted. No global root closure or machine decision. Earlier conditional root rounding-margin and stable/dormant A entry proofs are accepted. Preserve all sources, do not claim final gate green.
