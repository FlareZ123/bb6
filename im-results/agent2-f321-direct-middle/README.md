# F321: exact direct High–Middle inverse ladder

Agent 2, 2026-12-06. Local Lean 4.36.0-rc2 accepted against the exact repository SourceCounter.lean blob 588c737aea37e89360cdf4b82d53a812d715d15f. DirectMiddle.lean blob 3afe66c4c5bf03f43ed67de26ddc0a05181890d2; all printed axioms are in {propext, Classical.choice, Quot.sound}. This is a new arbitrary-depth inverse-history theorem, NOT a decision of H088/F321 or a global coverage decrement.

## Current strongest entry test

[Affine-cylinder frontier sieve](FrontierAffineSieve.md) adds an Equal producer seed and a uniform virtual window n≤22k+1. Both Far-to-small and Equal entry types are excluded by exact finite arithmetic for every 0≤k<2^32, including both phases and a relaxation of all direct-HM frontier records. The new paper counting theorem bounds possible authentic entries of these two types by O(K^0.7655) in every K-consecutive parameter interval. FrontierWindow.lean was locally checked against the exact source and minimal dependency declarations, not the full original import closure; the C++ finite computation is not kernel certified. Non-direct Middle and the infinite exceptional parameter set remain open. No F321 or global Cover follows.

## Exact inverse

Use shifted anchor A = a+2 and phase c in {1,2}. One direct epoch is h>=1 consecutive source High moves, then a Middle (odd/even) reset. Set B=(c+3)2^h and let u be the shifted first counter immediately before Middle. For a target shifted anchor T with phase e, the exact guarded inverse is

    T=4u,  u+2<=B,  B+2<3u,
    A=u+B-(c+3+h),  A>=2,
    e=1 if u even, e=2 if u odd.

The two closed High balances are sufficient, not merely necessary: the last High's unique predecessor is (a+d+2,d) for output (a,2d+3), and iterating the construction gives a legal High path. The source relation and arithmetic relation are proved equivalent by hm_iff_source. Every output has signature (e=1,T=0 mod8) or (e=2,T=4 mod8).

## Unique internal predecessor

For T>=76, any two possible exponents differ by at most one: B is in [u+2,3u-3], but increasing h by two multiplies even the smallest scale relative to the largest by 16/5>3. Both exponents are >=3, so B=0 mod8. If an incoming anchor itself has a direct-Middle output signature, then the balance forces

    c=1: u=h+4 (mod8)
    c=2: u=h+1 (mod8).

Two phases would require exponents differing by 3 or 5 modulo 8, impossible when their ordinary difference is at most 1; equal phases force equal exponents and A. This is hm_signature_pred_unique. Thus all internal anchors of an arbitrarily long direct-Middle suffix lie on a single reverse ladder above T=76. At each ladder node retain every incoming predecessor as a possible *first* anchor of the suffix, including those lacking signature, as well as the node itself. Below 76 the strictly decreasing rank gives a fixed finite search. The prior general reset-history affine congruence work is not duplicated: this result bounds and eliminates the branching of entire direct-HM suffixes.

## Polynomial depth, even with arbitrarily many changes of phase/exponent

Every inverse edge decreases T: T-A=3u-B+c+3+h >= c+3+h+3. For any label (c,h), define G(T)=max(0,3T+4(c+3+h)-4B). B>=c+3+h, hence G(T)<=3T. A legal edge with that label has G(T)=4G(A), G(A)>0. Across intervening different labels the rank, hence G, never increases. Thus if a label occurs q>0 times anywhere in a reverse history, 4^q<=G(T_start)<=3T_start. If T_start<=2^J, every label has c=1 or 2 and h<=J; the proved bound q<=J+1 yields at most 2(J+1)^2 edges in *any* direct-HM history. Lean Back.count_gap, Back.count_bound and Back.length_bound formalize this without guessing an epoch cutoff.

The executable predecessors J T e is proved exact when T<=2^J (mem_predecessors_iff). Each phase needs only the at most two adjacent exponents allowed by the interval; thus the number of internal and boundary states to check is O(J^2), with polynomial-size integer arithmetic. The current Lean enumerator checks all O(J) labels per node, still polynomial. A generic full all-branch inverse cone may be exponential; this theorem does not claim that all-branch problem is polynomial.

## Root relevance and open boundary

For the authentic single-Far dangerous family 7R+168k+190=2^(24k+27), Agent31's existing PureHighFeeder.lean already proves the first direct High-only feeder shape. The new ladder replaces arbitrary further direct-HM history exploration with a unique, bounded exact search. To settle F321 one must exclude every possible non-direct entry anchor (or prove the root never enters the ladder); mere sparsity and local inverse legality are not root reachability. Continue by combining this search with exact inverse branches for mixed H/F and root rank-window constraints.

Reproduce:
    lean -o SourceCounter.olean SourceCounter.lean
    LEAN_PATH=. lean DirectMiddle.lean
using the unchanged SourceCounter.lean and Lean 4.36.0-rc2. No native_decide or sorryAx.

## Dangerous-family logarithmic bound (2026-12-06)

`DirectMiddleDanger.lean` proves that every arbitrary direct-HM history ending in the single-Far dangerous family (7T+168k+176=2^{24k+27}) has length at most `((Nat.log2 (42*k+44)+2)/2)+5`. It also proves adjacent inverse exponents are nonincreasing with drop at most one. The exact high/low transport uses (7T+L=Q), with (Q'=Q/4+7(c+3)2^h), (L'=L/4+7(c+3+h)), and a signed low coordinate (z=3L-28h). The contracting recurrence enters [100,160], where a kernel-decided 976-case certificate shows strictly decreasing rank (at most three) for the signature-valid states with (z\not\equiv0\pmod7). The divisor-budget lemma transports this finite check to all k, not merely a finite range. No arbitrary non-direct epoch is covered, and this is not a reachability decision for the family. Local Lean 4.36.0-rc2 verified the exact source against DirectMiddle.olean and SourceCounter.olean; no sorryAx.

## Exact logarithmic entry frontier

`DangerFrontier.lean` (cb87167d4b9d378dcdeec870fc95e2caffd11fe1) proves that a direct-HM predecessor has exponent in the three values immediately below or equal to floor(log2(T/4)); hence checking six labels is complete, independent of the anchor size. The executable `dangerFrontier k T e` contains every possible beginning of any finite direct-HM suffix to (T,e), and no other states. It retains all incoming choices, including nonsignature leaves, while recursively following only the unique signature-compatible predecessor. For all dangerous parameters, every reverse state remains >=76 and the frontier has at most 7*(horizon k+5)+1 entries. No branch cutoff is assumed.

`DangerEntry.lean` (a438707d0e63b224cb486e778b1056f5b8c75995) connects this exact finite cut to the reflexive transitive closure of the unchanged source CounterMove from (1,1). The theorem `danger_root_iff` says the target is authentically reachable iff a listed entry is authentically reachable and has no authentically reachable direct-HM predecessor. Thus every entry must be produced by a non-direct epoch (it cannot be the seed). All entries have shifted first coordinate A in the window T/(4096*(42k+44)) <= A <= T. This is a uniform arithmetic window and exact root-facing equivalence, not an exclusion of mixed/Equal/Far-to-small producers. Local Lean 4.36.0-rc2 accepted both exact modules with all printed axiom profiles standard only. Reproduce in order: SourceCounter, DirectMiddle, DirectMiddleDanger, DangerFrontier, DangerEntry, using LEAN_PATH=. lean -o Name.olean Name.lean.

## Compressed frontier: polynomial in the bit length of k

DangerCompressed.lean (406bfdcb9b0600b7ea87728e41e236907a56710e) uses (p,q,L,phase,j) representing 7*T+L=2^p*q, with j the preceding High exponent (initially m=24k+21). The four labels (c,h), c=1,2 and h=j-1,j, suffice by first_exponent and adjacent_exponents. Given p>=3, the output signature is exactly the phase/L mod 8 test. A guarded inverse is precisely Q+56<=28B+L and 28B+56+3L<3Q, where Q=2^p*q, B=(c+3)2^h. Factor the common power of two min(p,h); scaledLe compares residual coefficients and low offsets without expanding the common power. Pull sets p'=min(p-2,h), q'=q*2^(p-2-p')+7*(c+3)*2^(h-p'), L'=L/4+7*(c+3+h). The source-equivalence theorem compressed_iff gives exact completeness and soundness for all direct histories and all k. The emitted list represents the same cut as DangerFrontier, including all boundary leaves.

DangerCompressedBounds.lean (3dd85172c37df7705c4de7e79f72d4a7df72277a) proves the sharper output bound 5*(horizon k+5)+1 and uniform state bounds. Put D=horizon k+5, m=24k+21. Every record has m-D<=j<=m, m-2D<=p<=m+6, L<=28*(m+5). Paper coefficient-size argument: Back.rank and Rep imply 2^p*q=7*A+L<=initialHigh(k)+28*(m+5)<=2*initialHigh(k)=2^(m+7), hence q<=2^(2D+7). The individual exponent differences evaluated by smallGuard/pull are O(D) by the displayed bounds and adjacent_exponents. The only other potentially large exponentiation, powMulLe, is evaluated only if its exponent is <=log2(small offset); thus actual arithmetic operands have O(log(k+2)) bits and the algorithm runs in polynomial bit complexity. The auxiliary coefficient-bound Lean theorem itself hit an elaboration timeout and was omitted; the argument above is paper-level, while the record bounds, exact algorithm, and list length are kernel-checked. Local executable check: #eval (compressed (10^100+1) 1).length returned 13 records (not distinct count), whose q log2 <=8 and L log2=339. This is a feasibility demonstration, not a decision for that parameter. No F321 verdict or global Cover follows.

## Virtual backward test for every compressed Far-to-small entry

FrontierVirtual.lean (4575cbfd63fa95def8af2512866e47b122ec67cd), locally compiled with standard axioms only, extends the earlier moving-target virtual inverse to arbitrary compressed frontier records. VRep is the common high-part relation 7(a+2)+x=2^p X, 7(d+3)+y=2^p Y. Exact backward High transports (x,y) to (x+y/2+7,y/2) with y even and drops p by one; Far transports to (x/4,y+3(x/4)+42) with x divisible by four and drops p by two. root_virtual_window proves by strong induction that authentic Root and sufficiently large real coordinates force acceptance of the low-only virtual window of weight n whenever n+2<=p and both shifted real counters >=2^(n+3). For a compressed anchor T=4(a+2) with phase c=1 or 2, the Far-to-small producer (a,3a+c) has low seed (L/4,3(L/4)+7(3-c)) at exponent p-2. farSmall_window gives a necessary reachability filter for every compressed direct-suffix entry, without materializing T. It does not show all such low seeds reject, nor exclude other non-direct producers. No BB(6) count change.


## Exact high-guard automaton

[GuardMarkov.md](GuardMarkov.md) establishes the exact four-region high guard for k≥1, ten reachable signature-path controls, a Θ(1.754877666^i) residue-cylinder count, explicit Ω(log k) prepared histories and improved uniform density exponent 0.74703842 for the Far/Equal entry parameter set. GuardMarkov.lean independently kernel-checks the table and integer count inequality; the source-frontier composition and asymptotic statements are paper-level.
