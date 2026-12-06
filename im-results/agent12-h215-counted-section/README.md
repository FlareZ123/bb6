# H215: counted arbitrary-tail sections

Literal `1RB---_1RC0LD_0LB0RE_1LB1LC_1RD1RF_1RD1RA`, A1 halt, selected unresolved Raw15 premise H215. Intermediate work, not a decision. The main open obligation is a blank-root-linked invariant across terminal, final-pair, bounded-inner defect and right-stack cuts. The bounded-inner defect family now has a positive counted return for both parities, preserving nominal mass and explicitly exposing the remaining wide and nested section cuts. The short marked-terminal frame family also returns with explicit size control, even when the inner alternating exponent is zero. Upstream structural stack closure at cryptids pin 6956fc57fe2e381f16b668471b138e89271cbf92 does not establish a verdict.

## Blank-root continuation

[H215RootExact.lean](H215RootExact.lean) specializes a new exact-clock zero-separator, unary-residue-one, odd-defect identity to the certified section282. It gives

`doubleSection 873120 402975 9671438 4835716 0 0 → terminalSection 13163907 0 0 2`

in 269466530982213 ordinary steps. Conditional only on the already certified section282 reachability at time 130177570855276769999, the exact new root endpoint is at time 130177840321807752212. The new theorem retains all parameters, instead of merely a lower mass bound. It composes existing parametric transition lemmas, so no additional giant literal trace replay is required. The local composition preflight used axiomatized interfaces for already established imported lemmas; full-source CI [47572276642](https://github.com/FlareZ123/bb6/actions/runs/47572276642) passed. This is a finite root continuation, not a proof of infinite iteration.

## Strengthened section invariant

[H215Balanced.lean](H215Balanced.lean) replaces a mass-only candidate with explicit balance `3*j ≤ 2*k` for sections with leading alternating block P^k and unary run 1^j. Its grammar includes bare/marked single blocks, bare/marked final pairs, and inner defects `P^k 00 1111 P^b terminalTail(tag)` for 1≤b≤6 and tag≤1. For large mass (≥64) it implies enough leading pairs to invoke uniform defect macros. The new `balanced_compact_defect` covers both parities, all four compact tail kinds, p≤4, and arbitrary right triple count. The even defect formula gives j'=d−3+rho+p and k'=3a+3 with d+q+rho=2a+r; hence 3j'≤2k' directly. Odd exits have j'=0. The theorem preserves a precise lower mass bound. `balanced_terminal_scan`, `balanced_terminal_section`, `balanced_pair_noncritical` and `balanced_one_defect` prove positive, mass-increasing returns within this stronger grammar for all single-block sections, every noncritical final pair, and inner defect b=1 (both tags). `balanced_noncritical_return` unifies these, **conditional on excluding marked residue-one pairs and b>1 inner defects**. Those conditions are not assumed for the actual orbit. This is not yet a complete invariant. Prior source CI [47573499106](https://github.com/FlareZ123/bb6/actions/runs/47573499106) failed at the c0Tail/markTail simplification; the explicit definitional-equality repair is included with the bounded-inner extension. Full tracked-source acceptance of the repair and the 36-row extension was obtained in [CI 47594510336](https://github.com/FlareZ123/bb6/actions/runs/47594510336). An exploratory compressed simulation of 3000 sections after the exact root endpoint suggested 3j≤2k, but the stated theorem is parametric and independent of that experiment.

## Bounded inner defects: complete return into explicit cuts

[H215ShortC0.lean](H215ShortC0.lean) covers all 36 rows `C0(1^s P^b terminalTail(tag); Z^z w)`, with 2≤b≤7, s≤2, tag≤1, z≥2 and **arbitrary untouched suffix w**. The first two triples suffice for a fixed literal return to A0; a single sweep absorbs the other z−2 triples. The exact clock is the fixed row cost plus 14 times half the resulting triple count (rounded down). The mass loss is at most four, uniformly in z. All fixed identities are proved by chains of at most 40 literal transitions, not a simulator trust assumption.

[H215BoundedInner.lean](H215BoundedInner.lean) composes those exits with the uniform even/odd defect drains. For every k≥14, 2≤b≤7, tag≤1, rho≤1, the section A0(11 P^k 00 1111 P^b terminalTail(tag); 1 Z^rho blank) has a positive counted return preserving at least its input nominal mass. The even outer branch returns a wide pair with separator balance 3j≤2k′. The odd branch returns to the previous BalancedSection in 32 of 36 C0 exit rows; two rows (b,tag,s)=(2,0,2),(3,0,0) produce the identical nested defect 00 1111 00 1111 P 001, and two rows (6,0,2),(7,0,0) produce a marked length-seven inner defect. The latter is itself within the proved input range. The wide pair (residue-one corridor), nested defect and original marked critical-pair cuts still need return closure; this does not prove a global invariant.

Local Lean 4.36.0-rc2 accepted all 36 arbitrary-tail identities and the unbounded triple absorption, using the exact copied relative primitive core and sweep proof, with standard axioms only. The integration body passed against a local interface with the existing even/odd defect and entry theorems axiomatized; this is not full tracked-source acceptance. The existing manual workflow now checks both modules and the repaired Balanced proof. No H215 verdict or parent Cover is claimed.

## Wide-pair return closure up to one existing critical cut

[H215Wide.lean](H215Wide.lean), accepted by [CI 47594971730](https://github.com/FlareZ123/bb6/actions/runs/47594971730), generalizes the bounded-inner scan to arbitrary q accumulated right triples and p≤4 unary cells before the inner block. It proves mass-nondecreasing positive returns from every wide pair with b=2..7, tag≤1 and separator residue zero or two. Residue zero merges the two alternating blocks; residue two reduces the inner exponent by one, then uses the compact or bounded-inner defect theorem.

[H215ShortCorr.lean](H215ShortCorr.lean) handles all twelve residue-one corridor payloads b=1..6, tag≤1. A fixed prefix of eight right V pairs suffices to reach A0 with an even right triple prefix; at most six original V pairs are consumed. Absorb those triples then transfer all remaining V pairs in a single exact sweep, leaving an arbitrary right suffix untouched. Nominal loss in the finite prefix is at most three. The new [H215WideCorr.lean](H215WideCorr.lean) composes that identity with the existing residue-one transport and balanced scan formulas: every large balanced wide pair now has a positive mass-nondecreasing return, either to BalancedSection (eleven of the twelve corridor rows) or to a marked critical scan B1(P^k 1 P 001; K Z^v blank), with k≥14 and 3v+1≤k. This is the same critical nested phase as the original marked residue-one pair, but starting after accumulation of triples. The local proof bodies passed exact-core/interface checks; full-source CI pending. The nested tail and critical phase still prevent full closure.

## Exact local Lean identities

H215Macro.lean uses nearest-first infinite tapes; displayed state/scan constructors exclude the scanned cell from both arguments. Write P=01, V=10, J=111, Z=101, K(W)=0101 W, S=110110. Superscripts are repetitions, U,W arbitrary tails. Each arrow is a counted run of the literal ordinary transitions.

- B1(P^k J^j U; V^a 0 W) -> B1(P^k U; V^a 0 Z^j W), cost j(6(k+a)+9).
- C0(V^k J^j U; W) -> C0(V^k U; Z^j W), cost j(6k+9).
- C1(V^k J^j U; V^(a+1) 0 W) -> C1(V^k U; V^(a+1) 0 Z^j W), cost j(6(k+a)+9).
- D0(V^k J^j U; P^a 00 W) -> D0(V^k U; P^a 00 Z^j W), cost j(6(k+a)+15).
- B1(P^(k+2j) 00 U; K W) -> B1(P^k 00 1^j U; K Z^j W), cost j(6k+6j+15). Dominant double-zero-defect drain: its induction sums variable-length shuttles, eliminating a quadratic number of individual movements.
- A0(11 P^k U; S^j W) -> A0(11 P^(k+3j) U; W), cost 14j.

Lean 4.36.0-rc2 accepted the local macro proofs and transport with only propext and Quot.sound; local transport used exact copied Frontier definitions, not the complete upstream module. Manual CI checks the transport against the actual tracked Frontier.lean. run_transport is the generic exact bridge, including any subsequently proved counted identities. No sorry or native_decide.

## Experimental accelerator

A fixed-horizon local run on 2026-12-04 reached exactly 100000000000000000000 ordinary steps, D0 at head -8971670, support [-24775492,984], 217003513 accelerator events, 281 A0 edge returns; no halt. This is computational evidence only; not a weighted bound, nonhalting proof, or a new BB6 lower bound. Counts beyond representable tape/clock limits are unsupported.

## Next mathematical target

Close a parametric return system at A0(11 L; 1 blank). Actual first such edge occurs at time 104 in the simulator, with L=(01)^4 001. Edge samples show pure alternating, alternating plus unary, and more complex defect tails. Do not assume a broad regular edge invariant: prepared A0(1101110101001;1 blank) halts after 311 ordinary steps; A0(110101011101001;1 blank) returns after 93 steps with a triple-zero defect. Those are prepared configurations, not the blank orbit. The candidate pure residue family is now proved below. These section families do not yet constitute complete closure.

Reproduce with `g++ -O3 -std=c++17 rope.cpp -o rope && ./rope macro 100000000000000000000 1000000000 120`. The reference raw mode executes individual steps. The fixed-horizon endpoint and macro counters are in horizon.txt. The hash field is not computed beyond two million support cells (nor for sig(false)); the default printed value is not a tape hash in those cases. Use only finite horizons within the 64-bit tape-length/head and 128-bit clock limits. This is a research simulator, not a certified evaluator.

## Parametric section returns (original-source CI accepted)

First source CI [47375237692](https://github.com/FlareZ123/bb6/actions/runs/47375237692) accepted the counted shuttles and generic transport against the actual tracked Frontier.lean. New H215Section.lean proves, with only propext and Quot.sound:
- P(k)=A0(11 (01)^k;1 blank), R(k)=A0(11 (01)^k 001;1 blank). P(6n+5) -> R(6n+7), cost (3n+2)(18n+33)+37n+85.
- R(6n+1) -> R(6n+4), cost (3n)(18n+21)+37n+73.
- A0(11 (01)^(4n+8) 00 U;1 blank) -> A0(11 (01)^(3n+9) 1^(2n+1) U;1 blank), cost (2n+4)(12n+39)+14n+59, arbitrary untouched infinite U.
- Blank reaches R(4) after exactly 104 ordinary steps (axiom-free relative source theorem).

H215SectionTransport.lean lifts all of these to the original absolute source semantics. Local compilation succeeded using the exact copied Frontier definitions; [Second source CI 47376456788](https://github.com/FlareZ123/bb6/actions/runs/47376456788) accepted these modules at commit d4ccbb6545fe7335bbb35cb7b72936ac01649a44. The section rules are infinite families, not a proof of infinite iteration of the actual seed. In particular R(4) itself is outside the arbitrary-tail 4n+8 domain, and other branches are open.

## Two-parameter sections and transverse contraction

H215Higher.lean extends the fixed-residue returns. Put a=n+2 >=2, b>=0, with arbitrary untouched U. Exact rules:
- A0(11 P^(4a) 1^(6b) 00 U;1 blank) -> A0(11 P^(3(a+b+1)) 1^(2a-3) U;1 blank). Cost 10+(24a+9)(2b)+2a(12a+15)+21+14(a+b).
- A0(11 P^(4a+1) 1^(6b+5) 0 U;1 blank) -> A0(11 P^(3(a+b+2)) 1^(2a-3) U;1 blank). Cost 10+(6(4a+1)+9)(2b+2)+2a(12a+15)+21+14(a+b+1).

The second rule uses the new residue-two shuttle B1(P^(k+1) 110 U; K W) -> B1(P^k 00 U; K Z W), exact 6(k+1)+9 moves.

For U=blank, if the second rule's output again has the same branch parameters a',b', its parameter equations are 4a'+1=3(a+b+2), 6b'+5=2a-3. Define d=5(a-3b)-21. Then 4d'=-d and 4a'+3b'=4a+3b+1. As d is never zero on integers, any t consecutive such parameter links obey 4^t | |d0| and 4^t <= |d0|. Therefore this branch alone cannot be an infinite affine regime. H215Contraction.lean formalizes the arithmetic (including the universal no-infinite-chain theorem). The link is a statement about repeated parameter equations, not a proof of closure or classification of every tape shape. Local Lean accepted both modules, standard axioms only; [CI 47377361754](https://github.com/FlareZ123/bb6/actions/runs/47377361754) accepted these two new modules. No global decrement claimed.

H215Branch.lean now proves uniqueness of the two unary tape parameters by evaluating exact tape indices. It links the affine arithmetic to actual counted section runs: `unary_branch_bound` bounds all consecutive such links and `no_infinite_raw_unary_branch` rules out an infinite sequence of these exact-duration original BB6Coverage runs alone. Local Lean accepted all declarations. This does not imply H215 halts or never halts; it forces eventual departure from one branch if that branch is followed successively. Final branch source CI [47377729502](https://github.com/FlareZ123/bb6/actions/runs/47377729502) passed.

## Prepared obstruction and second actual blank edge

H215Obstruction.lean proves directly by primitive reduction that A0(1101110101001;1 blank) reaches A1 after 311 ordinary steps and its next query is undefined. This prepared tape has a short internal unary block and terminal 001 marker, so a broad proposed invariant admitting it cannot establish nonhalting. No reachability from the authentic blank seed is claimed. The same file proves the actual blank run reaches pureEdge(6) at 203 ordinary steps, following markedEdge(4) at 104. Both are lifted to the exact original primitive semantics. Full source CI [47378047744](https://github.com/FlareZ123/bb6/actions/runs/47378047744) passed all modules.

## Cubic nested phase of the critical section

For nearest-first words, let (I(i,r,w)) be A0 with left 11 P^(6i+9) J^i 1 followed by blanks, and right V^r w. The new module H215Nested.lean proves (full-source CI [47386162260](https://github.com/FlareZ123/bb6/actions/runs/47386162260), success at 6f257071) the counted identities

- I(i,r+2,w) → I(i+1,r,w), exactly 90i²+388i+552 primitive moves;
- I(0,r+2t,w) → I(t,r,w), exactly 30t³+149t²+373t moves;
- F(3m+1) → I(0,9m+1,K Z^(2m) blank), exactly 108m²+72m+294 moves.

Thus choosing t=floor((9m+1)/2) collapses the expensive phase into a single polynomial-cost transition, leaving r=(9m+1) mod 2. The arbitrary suffix w is preserved. These identities are proved by composition of the existing counted shuttles, fixed primitive runs, and induction, rather than extrapolation from finite simulations. Local Lean 4.36.0-rc2 accepted the new theorem bodies against a harness with the exact imported lemma signatures; that harness axiomatized imported lemmas and is not full original-source certification. The existing manual workflow passed against the actual imports and H215NestedTransport.lean. This is a prepared-configuration theorem, not yet a blank-root verdict, and does not decide the other F residues.

For m=4n+3, H215Exit.lean completes the zero-corridor exit with arbitrary left suffix l:

A0(11 l; K Z^(2(4n+3)) blank) → A0(11 P^(9(n+1)) 1^(6n+5) l; 1 blank), cost 216n²+476n+259.

The proof uses a constant eight-step seed, the existing sweep/drain lemmas, and exact parity alignment. Composing with critical_nested yields the counted return for F(12n+10), retaining two alternating/unary block pairs. This return is not a classification of the following section. Full-source CI [47386869770](https://github.com/FlareZ123/bb6/actions/runs/47386869770) passed at 8b59eec5.

### Generalized shuttles and the full F(48u+28) return

H215General.lean proves the two-sided defect drain with arbitrary corridor V^a 0 W, cost j(6(k+a)+6j+15), mapping B1(P^(k+2j) 00 U; V^a 0 W) to B1(P^k 00 1^j U; V^a 0 Z^j W). A two-cell residual rule similarly preserves an arbitrary right corridor. The nested iterator also works from an arbitrary initial i, at cost innerTotal(i+t)-innerTotal(i).

H215ExitMore.lean resolves the odd-m zero-corridor exit prefix and gives the complete return from F(48u+28):
A0(11 P^(144u+84) 1^(96u+55) P 001; 1 blank) maps to
A0(11 P^(39u+27) 1^(18u+9) P^(432u+254) 1^(216u+124); 1 blank).
The exact primitive cost is criticalPrefixCost(16u+9)+innerTotal(72u+41)+7128u²+9580u+3229.

For u=22387 (x=1074604), the cost is **125643776166038834235** and output block exponents are (873120,402975,9671438,4835716). Combined with the experimental section-281 time 4533794689237935764, this predicts section 282 at 130177570855276769999; the theorem is conditional on the prepared section input, not a certificate of its authentic blank-root reachability. Local theorem bodies passed interface preflight. Original-source CI [47389312832](https://github.com/FlareZ123/bb6/actions/runs/47389312832) passed at 62ec3fa.

## Prioritized remaining section (experimental census)

In the fixed 10^20-step trace, 281 A0 edges were observed (280 complete inter-edge intervals). Input shape predicates for the proved families cover 60 of 280 (50 even-unary, 6 marked residue-one, 4 remainder-two). This is an empirical shape census, not an accepted closure or proof that these are the first returns. The largest completed interval (edge 247→248, cost 4,373,715,445,587,174,419) starts at P^1052616 1^701743 P 001 after the initial 11, and ends at P^3223647 1^2149097 P 001. Both lie on the critical family F(x)=A0(11 P^(3x) 1^(2x−1) P 001;1 blank). The final unfinished interval begins edge281 at step 4,533,794,689,237,935,764 with P^3223812 1^2149207 P 001 (x=1074604); it accounts for the remaining 95,466,205,310,762,064,236 moves of the 10^20-step horizon. This exact shape dominates the unresolved cost. Small F(x) experiments show strongly varying growth and exit shape; do not infer a single affine recurrence or invariant from the large pair. The new cubic nested phase handles F(3m+1), including both large observed examples. The full return at x=1074604 is now characterized. Focus next on closed section-family induction and the other F residues, rather than brute-force horizons.

## Proof-carrying periodic compressed evaluator

H215Compressed.lean proves sound equality of finite periodic-segment words followed by implicit zeros, using at most the product of the two periods per overlap. H215Cert.lean gives sound counted specifications for eleven macro kinds and literal single moves. H215Evaluator.lean checks all speculative packing and macro input matches before using them; fallback is the ordinary move. Its walk_seed_sound theorem connects any successful finite compressed walk to exact primitive reachability from the relative blank. H215EvaluatorTransport.lean connects this to the tracked Frontier model. Local interface preflight passed; original-source CI [47391887684](https://github.com/FlareZ123/bb6/actions/runs/47391887684) passed at 78bf424, including transport. The local harness had axiomatized only imported macro signatures.

The reproducible compiled-mode experiment H215Demo.lean (lean --run with the compiled imports) evaluates 32,925 events from the blank seed to observed section 282, with clock 130177570855276769999 and the precise four block exponents above. This agrees with independent Python arbitrary-precision experiments, but a compiled-mode evaluation is not itself a kernel certificate. The cursor's section counter counts observed accelerator endpoints, not necessarily every intermediate A0 configuration. No infinite execution or halt verdict follows.

### Concrete blank-root certificate generator

H215WalkJoin and H215Generate282 generate 330 literal checkpoint definitions from compiled evaluation, then independently kernel-check every 100-event chunk (last 25) with ordinary `decide`, compose all chunks, and require the exact expected endpoint and 130177570855276769999 clock by definitional equality. certify282.sh compiles the 33 independent block modules, then H215Certified282. The generator is untrusted: the final theorem depends only on the kernel-checked chunk equations and proved soundness. The existing manual workflow has an opt-in certify282 input; the default remains source-only. First ten chunks passed local checking. Full concrete replay failed in run 47392568935: all 33 block modules compiled, but the final composition H215Certified282 hit Lean's recursion-depth limit. The corrected generator supplies explicit walk_join arguments, makes walk locally irreducible in the final join, and raises the final elaboration limits; the corrected complete replay passed [CI 47398354101](https://github.com/FlareZ123/bb6/actions/runs/47398354101) at 847588e3, including the final H215Certified282 theorem and original-model transport. Thus the literal blank-root endpoint and clock 130177570855276769999 are now kernel-certified, not just compiled-mode observations.

## Parity-complete defect phase and nominal mass identity

H215Parity.lean unifies the previous even-defect branches. With d>=3, arbitrary l, and d+q=2a+r, the prepared section A0(11 P^(2d) J^q 00 l;1 blank) maps to A0(11 P^(3a+3) 1^(d-3) l;1 Z^r blank), at exact cost 10+(12d+9)q+d(6d+15)+21+14a. For A0(11 P^(2d+1) J^q 110 l;1 blank), use d+q+1=2a+r and cost 10+(12d+15)(q+1)+d(6d+15)+21+14a, with the same output. Choose r=0 or 1. Both identities increase the nominal explicit word length (counting residual right triples and a common untouched tail) by exactly one. This is not a global tape-support invariant; explicit terminal zeros may be implicit. The r=1 endpoint is recycled by the residual-right families below.

For odd P^(2d+1) with zero residual unary, write d+2=3e+s. A0(11 P^(2d+1) J^q 00 l;1 blank) maps to C0(1^s l;Z^(e+d+q+2) blank), cost 10+(12d+15)q+d(6d+21)+16+9e. This groups all three unary residuals of the odd-defect phase and leaves only the terminal C0 exit. Full-source CI [47393288940](https://github.com/FlareZ123/bb6/actions/runs/47393288940) passed at 4b2ae4fc. No global closure claimed.

## All terminal C0 exits after odd-defect drain

H215Terminal.lean closes the three terminal residues on a unary-ended left suffix. For d+2+p=3e+s, s in {0,1,2}, and e+d+q+2=c0Eat(s)+2a+r, the prepared section A0(11 P^(2d+1) J^q 00 1^p blank;1 blank) maps to A0(11 P^(c0Base(s)+3a) c0Tail(s);1 Z^r blank), exact cost 10+(12d+15)q+d(6d+21)+16+9e+c0Cost(s)+14a. The three triples (eat,base,cost) are (1,1,24), (1,1,22), (2,0,35) for s=0,1,2 respectively. Tail is 001 for s=0,1; tail is 00111101001 for s=2. Choosing r=0 yields a full return; r=1 leaves a triple. This is a general formula covering pure and marked odd edges and longer unary tails, not merely two fixed modular branches. Full-source CI [47393701890](https://github.com/FlareZ123/bb6/actions/runs/47393701890) passed at a8bb210d. The r=1 endpoint is handled by the residual-right section rules below where their left-shape hypotheses hold; the remaining nested families still require closure.

## Residual-triple recycling and further local mass increments

H215Residual.lean establishes A0(11 l;1 Z blank) → B1(l;V² 0 Z blank) in 22 steps, with arbitrary left suffix. For d>=3 and d+q+1=2a+r, a prepared A0(11 P^(2d) J^q 00 l;1 Z blank) returns to A0(11 P^(3a+3) 1^(d-2) l;1 Z^r blank), exact cost 22+(12d+21)q+d(6d+27)+38+14a. Nominal mass grows by two. The three odd terminal residue maps in H215Terminal instead grow nominal mass by 6,5,7 respectively. Both identities count residual triples on the right and explicit finite word lengths, not actual support when terminal zeros are implicit. Original-source CI [47394101993](https://github.com/FlareZ123/bb6/actions/runs/47394101993) passed at 56c90a6. These supply an additional edge in a future global closure proof, not a verdict.

H215ResidualTwo.lean extends the same residual-right output to A0(11 P^(2d+1) J^q 110 l;1 Z blank), assuming d+q+2=2a+r, at exact cost 22+(12d+27)(q+1)+d(6d+27)+38+14a. Nominal mass increment is again two. Full-source CI [47394391442](https://github.com/FlareZ123/bb6/actions/runs/47394391442) passed at 534f1ce.

H215HaltCheck.lean proves that advance returning none implies the literal primitive step is undefined; the evaluator cannot mistake a rejected heuristic macro for halting. Combined with a certified successful blank walk, it gives a conditional exact halt endpoint. Local interface preflight and full-source CI [47394576471](https://github.com/FlareZ123/bb6/actions/runs/47394576471) passed. No actual halting cursor has been found.

The corrected replay described above certifies section-282 reachability. No actual halting cursor or global verdict follows.

### Odd residual-right terminal closure

H215ResidualOdd.lean closes the missing odd alternating-block case for a unary terminal suffix. The exact primitive bridge B1(P 00 l; V² 0 Z w) → C0(111 l; Z³ w) takes 39 moves and preserves arbitrary tails; its proof is definitional reduction of the literal table. For d+3+p=3e+s, s≤2, and e+d+q+3=c0Eat(s)+2a+r, the prepared section A0(11 P^(2d+1) J^q 00 1^p blank; 1 Z blank) maps to A0(11 P^(c0Base(s)+3a) c0Tail(s); 1 Z^r blank), at exact cost 22+(12d+27)q+d(6d+33)+39+9e+c0Cost(s)+14a. The nominal mass increases by 7, 6, or 8 for s=0,1,2. The arbitrary-tail phase before the terminal exit is also proved. Choosing remainders s in 0..2 and r in 0..1 makes this a total prepared-family return (the accumulator is at least 3, while c0Eat≤2). The proof bodies and axiom-free fixed bridge passed local Lean 4.36.0-rc2 with exact imported theorem interfaces axiomatized. Full original-source CI [47397366432](https://github.com/FlareZ123/bb6/actions/runs/47397366432) passed at 94031dda, including explicit raw transport. Together with the even and residue-two branches this eliminates the residual-right odd zero-unary terminal case, but does not close one-unary or nonunary tails or the authentic blank orbit.

### Arbitrary one-unary block chains

H215OneBlocks.lean gives two exact fixed bridges, B1(101 l;r) → B1(l;010 r) in 3 moves and B1(100 l;r) → the same in 5. For arbitrary tails l,w and parameters k,q,a, draining J^q and sweeping P^k before the first bridge transfers B1(P^k J^q 101 l; V^a 0 w) to B1(l;0 V^(k+a+1) 0 Z^q w), cost (6(k+a)+9)q+2k+3; use +5 for marker 100. Define a finite list of (k,q) blocks, each ending in 101, followed by any l. The proved `one_blocks_run` processes the whole list, resetting the active right corridor to zero and stacking the pushed corridor suffix at each boundary. No bound on list length or either tape tail is required. `one_blocks_section` and `one_blocks_residual_section` connect both A0 section entrances to this scan, with initial right corridors 0 and 2. Nominal explicit word length is conserved by the block scan. All proof bodies pass local interface preflight; the fixed bridges have no axioms. Full tracked-source CI [47399528059](https://github.com/FlareZ123/bb6/actions/runs/47399528059) passed at ca0087b9, including explicit original transport. This is a general multiblock transformation, not closure of its resulting right-stack dynamics. The latter is the next mathematical target.

### Four complete noncritical F residue classes

H215FResidues.lean defines F(x)=A0(11 P^(3x) 1^(2x-1) P 001;1 blank), x>0. For x=6n+2, a marked residual-right intermediate section is recycled to A0(11 P^(18n+12) 1^(12n+4);1 blank). For x=6n+3, the output is A0(11 P^(3a+3) 1^(9n+2) 001;1 Z^r blank), with 13n+6=2a+r. For x=6n+5, it is A0(11 P^(3a+3) 1^(9n+6);1 Z^r blank), with 13n+11=2a+r. For x=6n+6, the output is the marked alternating section with exponent 24n+28. All four exact clocks are proved by compositions of the previous defect rules and the new 32/20-step marked bridges. The total theorem f_other_returns supplies a strictly positive run to an alternating/unary section with blank or 001 left terminal and r≤1 for EVERY positive x≠1 mod 3. The relative-model proofs passed local copied-interface Lean preflight; full tracked-source CI [47399528059](https://github.com/FlareZ123/bb6/actions/runs/47399528059) passed including the explicit original-source lift. This closes four of the six x mod 6 branches of this prepared family, not the full reachable orbit. Remaining x≡1 mod 3 branches require the nested-corridor exit classification.

### Terminal residue-one closure and last nested pair

H215TerminalOne.lean proves the arbitrary-right-tail marked_corridor_core: A0(11 P 001; V^(b+2) K w) → B1(P^(b+3) 00 11; K Z² w), cost 10b+126. An additional 21-step literal bridge makes this applicable to B1(blank;0 V^(b+3) 0 Z w). Thus the general terminal residue-one scan B1(P^k J^q 1; V^a 0 Z^(v+1)) maps to B1(P^(k+a+1) 00 11;K Z^(q+v+2)) for k+a≥2, at exact cost (6(k+a)+9)q+2k+5+10(k+a-2)+147. For k+a≥5, both resulting parities are covered by existing defect exits; terminal_one_returns gives a positive counted return to A0 with at most one right triple. Both original A0 section entrances are included. This removes the previously missing unary residue-one terminal branch for all sufficiently large alternating exponents.

H215NestedLast.lean reuses the same core to close the final single right alternating pair: inner(i,1,w) → A0(11 P^(6i+12) J^(i+1) 1;1 Z w) at exact cost 90i²+388i+538, with arbitrary right tail. A new 22-step bridge consumes the initial marker with arbitrary remaining tails. Together with the cubic nested phase, every critical input F(6n+7), n≥0, i.e. positive even m in F(3m+1), returns to A0(11 P^(60(n+1)+14) J^(9(n+1)+1) 1;1 Z blank). The exact clock is in critical_even_m_return. Its endpoint is now in the terminal_one_residual_section domain. These general proof bodies passed local copied-interface Lean checking and full tracked-source CI [47400957820](https://github.com/FlareZ123/bb6/actions/runs/47400957820) at 8cbda2e7. No global closure or H215 verdict.

### Remaining infinite critical residues (nonterminal C0)

H215Nonterminal.lean proves all three literal C0 nonterminal residues before an alternating block (s=0,1,2 in 6,1,4 steps), a 14-step A0 right-1100 bridge, arbitrary-right-tail odd defect and C0 exit macros, and a terminal one-unary scan where the input's own unary block supplies the first Z triple. These allow nonterminal right markers to be preserved, rather than requiring right blank. For m=8v+1, v≥1, and 13v+3=2a+r, F(24v+4) returns to A0(11 P^(3a+3) 1^(9v) P^(216v+38) J^(36v+5) 1;1 Z^r blank), generalizing the previous m=16u+9 theorem. H215CriticalFive.lean closes m=8v+5: F(24v+16) first reaches C0(P^(216v+146) J^(36v+23) 1;Z^(16v+14) blank), then returns to A0(11 P^(294v+204) c0Tail(2);1 Z blank). Both exact clocks are proved by composing the new arbitrary-tail macros; local copied-interface checks pass. Full tracked-source CI is pending. With the earlier m=4n+3, positive-even-m, and four noncritical branches, these cover all positive x except F(1), F(4), whose finite prepared executions must be checked separately. F-family totality will not imply closure of its output families.


## Current large-section return system (5 December)

The earlier F-family open cases are now resolved as prepared returns by H215SmallCritical and H215FTotal, not as a blank-root verdict. H215Pure (original-source CI [47404819175](https://github.com/FlareZ123/bb6/actions/runs/47404819175)) defines TerminalOutcome mass: A0 with left 11 P^k 1^j followed by blank, marker 001, or exceptional tail 00111101001 (the last requires j=0), k>=7, and right 1 Z^rho blank, rho<=1. Its explicit nominal mass is 2k+j+tail-length+3rho. The bare-terminal return theorem increases the mass by at least one.

H215Marked ([CI 47518767822](https://github.com/FlareZ123/bb6/actions/runs/47518767822), commit 921c263) proves seven axiom-free primitive identities and terminal_all_total, a positive-duration return on every TerminalOutcome of mass>=32. The output grammar MarkedOutcome allows the original terminal forms plus a final alternating pair (with or without 001 marker) after a unary block and the longer defect 00 1111 P^6 001. Mass increases by at least one, but those two additional grammar forms need separate closure. lift_terminal_all_total proves the same result for actual Frontier configurations.

H215Pair supplies three more arbitrary-tail primitive identities for C0(1^s 001;Z^3 w), s=0,1,2. Exact costs 54,118,52 respectively; output left tails are exceptional, P^6 001, P^4 001, and right 1 Z^2 w. The parity-uniform defect clocks and pair_noncritical_total close five of the six final-pair unary/tag residue classes (both right residues), returning to the original terminal grammar with mass growth. Only the marked pair with j=1 mod 3 is excluded. Its nested phase, longer defects and multiblock output still require closure. Local copied-interface preflight passed; original-source CI pending. No new machine decision, lower bound or global frontier decrement.

### Generalized critical marked-pair phase

H215Pair passed original-source CI 47519624370. H215NestedGeneral removes the special F parameter relation: arbitrary k,q,rho with j=3q+1 and marked pair suffix enter the exact cubic inner shuttle. Odd k+2rho returns to TerminalOutcome with growth (including q=0); even k+2rho reduces to NestedEvenOutput, a precise double-block payload or a bounded-width marker frame. Three new literal identities, exact even/odd positive-triple core clocks and transport to Frontier. Local copied-interface preflight passed; original-source CI pending. Remaining: double-block/frame closure and extended defect. No verdict or global frontier decrement.

### Right-frame scan and discharge

H215NestedGeneral original-source CI 47520734161 passed. H215Frame proves arbitrary-suffix even-defect and C0 exit clocks and the mass-bounded unary_frame_scan, completely closes marker-free frames, and discharges marked frames into either a B1 terminal payload with arbitrary triple count or a fresh defect before a large terminal payload. Both lifted theorems use literal original semantics. Local copied-interface preflight passed; original-source CI pending. Remaining: terminal scan with arbitrary triple count, double/defect payload recursion and extended defect. The marked-frame result is not global closure.

### Terminal scan and double-payload closure

H215Frame passed original-source CI 47521402617. H215TerminalScan proves terminal_scan_residual_total for every terminal tag/unary residue and both right residual flags, with arbitrary accumulated triple count v and mass >=32. It recycles the marked frame when the inner return has r=0; r=1 produces a fresh defect with explicit nondecreasing mass. H215Payload gives double_zero_total, a complete return for arbitrary independent block lengths and terminal payload whenever intervening unary count is a multiple of three (both right flags); defect_payload_reduce handles both parities and small a=0, preserving a strict nominal mass increase and producing PayloadCut double or frame. Local interface preflight passed. Original-source CI pending. Remaining: double residue 1 (V corridor frame), double residue 2 (small outer k and changing inner b), marked frames on arbitrary terminal payloads, extended tails. Do not equate any finite set of these lemmas with global closure.

### Double separator residue two

The first source run 47522372152 detected the `pushCorridor` unfolding mismatch in TerminalScan; fixed at 1821adb, source run 47522586938 succeeded including Payload. H215DoubleTwo now proves that for k≥7,b≥8, both left parities and residual flags, a double section with separator 3q+2 reduces to PayloadCut of strictly increased nominal mass, with a decrease of the inner alternating length by at most three. It uses no bounded simulation. Local interface preflight passed; original-source CI pending. Remaining: double residue 1, small leading/inner blocks, general payload frames, extended tails and a root-linked invariant. No machine verdict or global frontier decrement.

### All double separator residues

H215DoubleTotal supplies exact residue-one corridor transport and combines residues 0,1,2 into double_all_reduce for k≥7,b≥8 and mass≥32. Every return has strictly increased nominal mass, with a precise output in MarkedOutcome, PayloadCut or a new corridorPayload (right V^v followed by triple suffix). The last two classes still require closure. Local interface preflight passed; original-source CI pending. No new machine verdict. 

### Handoff: 2026-12-05 normal invocation

CI 47522963147 and 47523136837 succeeded on DoubleTwo and DoubleTotal. H215Corridor adds a new arbitrary-suffix sweep: A0 (11 l; 1 V^v 0 r) -> D0 (11 P^(v+1) l; r) in 4v+6 literal transitions. Its local copied-interface preflight passed. The r=1 residual triple preceding a nonempty right V corridor is removed by one a_sweep block (1 Z V = S); the r=0 sweep then applies after preserving the newly enlarged left block. This is a useful next route for the bare unary payload from unary_frame_scan. Original-source CI for H215Corridor not yet confirmed. Extended six-pair tails: exploratory direct large rfl proof was too slow; split into short explicit primitive chunks or compose existing arbitrary-tail transitions instead. These experiments are not certified findings. The unresolved proof obligations are arbitrary terminal payload frames/corridors, smaller blocks (including b=5,6,7), extended defects and root-linked invariant closure. No H215 verdict, no Cover discharge, no change to 37-obligation frontier, no exact BB(6). All work stays in im-results. Continue from the exact formulas and avoid repeating simulations or already-certified cases.


## 2026-12-05 arbitrary-suffix and small-defect advance

- H215SuffixScan, accepted original-source CI [47558221728](https://github.com/FlareZ123/bb6/actions/runs/47558221728), gives terminal_suffix_scan_total for every terminal tag and unary residue, k>=7, any accumulated triples and any untouched right suffix. SuffixOutcome records terminal, final-pair, or extended-defect left payloads with leading k>=3 and residual r<=1, without a lower nominal-mass assumption. 
- H215CorridorReduce, H215ZeroScan, H215SmallDefect all passed original-source CI [47559803505](https://github.com/FlareZ123/bb6/actions/runs/47559803505) at 267e6805. corridor_initial_reduce covers the entire original large terminal corridor class and either eliminates the V corridor or decreases its exponent by two, retaining a precise LeftPayload. Further recursion on final-pair/extended payloads is still open. terminal_zero_scan_total needs no preexisting right triple, accepts arbitrary suffix w, and returns a SuffixOutcome with nominal mass at least 2k+j+terminalSize(tag)-2. 
- Critical negative result: B1(00 1 P 001;K w) reaches A1 after 286 moves and is undefined after 287, for **every** infinite suffix w. Consequently B1(P^2 00 P 001;K Z^v blank) is undefined at 308 for all v. This excludes naive invariants based solely on nominal mass and grammar membership. Not a blank-root halt. even_defect_combined replaces the condition d>=3 by d+p>=3 for the exact even-defect return with arbitrary left and right tails. 
- H215DoubleContraction gives a new approach to the shrinking inner alternating block: on consecutive even-defect residue-two double returns, D=2k-4j+3rho-12 satisfies 4D'=-D+2-rho. D cannot be zero on a valid link, and 2|D'|<=|D|. An n+1 link chain requires 2^n<=|D(initial)| and decreases b by exactly n+1. Thus if |D(initial)|<2^L and b(initial)>=L+7, all such chains keep b>=7. The arithmetic proof passed local Lean; the exact machine-link integration passed full tracked-source CI 47561710170 at 4e7e0218. This does not yet constrain other branch types.
- Next: use the zero-suffix scan to discharge general right frames, then close extended-defect and small payload cases with stronger structural conditions; connect all such returns to the authentic root. No H215 verdict, Cover discharge, or frontier decrement.


## 2026-12-05 integrated balanced critical phase and root bridge

Full original-source Lean CI [47561710170](https://github.com/FlareZ123/bb6/actions/runs/47561710170) succeeded at 4e7e0218a39a2d49d1c1422173208733c6f3512e, including H215DoubleContraction, H215DoubleExit, H215FrameDischarge and the initial H215NestedDoubleExit (inner b>=8). DoubleActive means k>=7 odd, j mod 3=2, b>=1, rho<=1. double_active_exit is genuine strong-induction termination on |D|, not only a bound on finite chains; double_active_exit_safe guarantees a parity/residue exit with both blocks >=7 given j<=k, outer mass>=24, |D|<2^L, b>=L+7. Outer mass grows by 3+rho per step. For balanced critical marked pairs, the explicit nested entry D=-floor(3a/2)-eps-10 and b=6t+9 make that bound automatic. Frame discharge now retains all three left grammars, with or without a marker.

The following later modules passed local Lean 4.36.0-rc2 proof-body checking using exact imported-lemma interfaces (axiomatized imports locally, NOT full original-source certification). Their real repository files import the actual proven modules. At checkpoint, full source CI [47563028215](https://github.com/FlareZ123/bb6/actions/runs/47563028215) and [47563348265](https://github.com/FlareZ123/bb6/actions/runs/47563348265) are queued. Older superseded own runs were canceled to reduce duplicated CI; no other agents' runs were touched.
- H215NestedDoubleExit strengthened b>=10 with L=6t-1. H215NonrepeatExit removes the repeating double constructor entirely after guard exit, giving section/frame/corridor; H215PostDouble discharges their first frame/corridor step to PostDoubleCut, with at most three nominal mass loss.
- H215TinyDouble handles every small even a=0,2 and eps=0,1. In particular tiny_double is an exact 146-transition identity on A0(11 P^3 11 P l;1 Z blank) to A0(11 P^6 l;1 Z blank), for arbitrary l. H215CriticalPost critical_balanced_all_post covers ALL k parities, q including zero, and nested parity, provided k>=7, rho<=1, 3q+1<=k, and mass 2k+3q+6+3rho>=32; returns by positive counted run to PostDoubleCut 32. It also supplies lift_critical_balanced_all_post for original BB6Coverage.run. PostDoubleCut is an honest intermediate grammar (MarkedOutcome, SuffixOutcome, GeneralFrameCut or CorridorCut), not an invariant.
- H215Root282Post root282_sem checks the literal prior endpoint against canonical doubleSection(873120,402975,9671438,4835716,0,0) via sound compressed equality, using no new trace evaluation. root282_to_marked composes the prior blank-root run at 130177570855276769999 with the residue-zero return, yielding later reachable MarkedOutcome 26327808. This theorem takes the previously certified reachability as hypothesis; H215Generate282 now emits certified282_marked combining exact_endpoint and certified282 on optional full replay, but that modified generator has not been replayed this invocation.
- H215PairSuffixPost adds marked_defect_suffix_general for arbitrary p and untouched suffix, pair_suffix_even_residue (both pair tags, separator residues 0/2), and corridor_recur: after any SuffixOutcome on V^m 0 Z^z, m>=2,z>=1, either absorb all m pairs or remove two right pairs and prepend three left pairs. terminal_corridor_recur and pair_corridor_recur give positive counted transitions with at least one nominal mass growth. Further work needs m=0,1 boundaries, output k=6 or smaller, pair residue1 before arbitrary suffix, extended grammar and structural invariant. Do not equate this local recurrence with full termination.

### Small marked-terminal frame closure (new exact source)

[H215ShortFrame.lean](H215ShortFrame.lean) gives one counted return theorem for **every** marked terminal frame with inner exponent (0≤b≤6), marker flag (0≤m≤1), and arbitrarily many right triples (z≥2). It uses the literal table to prove fourteen fixed-prefix identities before an untouched arbitrary suffix and then the proved A sweep, not a finite experiment in z. In particular, if its table row is ((c,k,L,t)), then

`B1(P^b 001; 0 (100)^m Z^z blank) → A0(11 P^(k+3 floor((t+z−2)/2)) L; 1 Z^((t+z−2) mod 2) blank)`,

with exact cost `c+14 floor((t+z−2)/2)`. The final leading alternating exponent is at least (3 floor((z−2)/2)). The output nominal mass is at least (2b+3z+3m), i.e. at most three less than the input nominal mass including the 001 marker. The exceptional tails are explicitly enumerated: in addition to the known terminal and marked-pair forms, (00 1111 P^5 001) and (00 1111 P^6 blank) occur. Treat these as new bounded-inner defect obligations, not as already covered by the existing extended-six grammar. This removes the prior small-inner marked-terminal frame gap for (u=0) and (z≥2), including inner exponents zero and one; unmarked terminals and arbitrary unary payloads are not covered by this theorem.

Local Lean 4.36.0-rc2 accepted the exact literal identities and parameterized sweep/mass proof against a minimal copy of the actual relative core, using no axiomatized imported lemmas. The local transitive axiom profiles are standard (propext, Quot.sound, and Classical.choice only in the mass proof). The tracked-source module is committed at [fd0d0808](https://github.com/FlareZ123/bb6/commit/fd0d08085d6de56b7f9886ccfa6ffb2b7b0f39e6); full-source CI [47571514728](https://github.com/FlareZ123/bb6/actions/runs/47571514728) passed. Prior critical post and pair-suffix sources passed [47563028215](https://github.com/FlareZ123/bb6/actions/runs/47563028215) and [47563348265](https://github.com/FlareZ123/bb6/actions/runs/47563348265). The short-corridor boundary source exists; the same full-source run passed the short-corridor boundary source.

**Remaining closure:** handle the bounded-inner extended tails (including the two new shapes), the short corridor boundaries, pair residue one before arbitrary suffix, and an invariant relating leading-block size and balance to nominal mass. The prepared arbitrary-suffix halt counterexample still forbids a mass-only argument. None of these frame results alone proves H215 nonhalting or yields a global Cover.


### Critical marked scan after corridor transport

`H215CriticalScan.lean` joins the exceptional wide residue-one cut to the existing cubic critical phase without replaying the unary drain. Odd critical corridors return directly to `BalancedSection` at mass at least `15*t+3*q+35`; even critical corridors return to `PostDoubleCut 32`, preserving the remaining post-double obligations. All wide separator residues now reduce to the same existing grammar/cuts. This is not a blank-orbit closure theorem.


### Quantitative even critical exit (CI pending)

The new candidate strengthens the shrinking double-chain invariant: `doubleOuterMass(s)+2*s.b+n ≤ doubleOuterMass(t)+2*t.b` after n links, while `3*j≤2*k` is preserved. The generated nested branch uses `L=t+3` rather than `6*t-1`, yielding at least `5*t+6` surviving inner pairs. All even critical subbranches are targeted with mass floor `15*t+17`; this would preserve the entire input mass through critical scan and wide-corridor entry, rather than reducing the guarantee to 32. Full Lean CI is required before using these strengthened results.


### Arbitrary-suffix near-balance (candidate, CI pending)

`H215NearSuffix.lean` adds a strengthened suffix grammar with `3*j≤2*k+3`. All terminal scans (including zero-right-stack scans) and noncritical pair scans with separator residues 0/2 are proved by the existing exact macro rules while carrying this bound. A defect with at most five unary cells suffices; absorbing two or more triples removes the slack. Thus the plain payload-frame cut can return directly to `BalancedSection`, not merely the weaker `SuffixOutcome`. The same bound will permit a quantitative corridor induction. Full Lean CI pending.
