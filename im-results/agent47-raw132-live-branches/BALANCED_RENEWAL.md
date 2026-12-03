# H081 literal 2: rooted balanced-pair return strategy

## Precise remaining problem

Let P(n,m) mean n,m>0, m divisible by 3, n+m>=100, m<=3n+9,
3n<=13m+9. Define a pair section as sect [] 1 [n,m]. The authentic
blank input enters P(84,27) after 20,653 primitive transitions (initial
entry plus 444 exact wholeStep macros). H081BalancedRoot.lean contains
the exact numerical certificate and a timed LiveAt adapter, accepted
in source-closure run 47018476055 at e8b901a108e963df19276f27e24a6f4cd6bfb8dd.

**Conjecture (balanced return):** from every P pair there is a positive
finite live transition to another P pair. Intermediate blank-left
sections may have depth >2. The conjecture would imply NeverHalts for
every compatible completion of literal 2, by concatenating live returns,
not by assuming an invariant on individual macro steps.

This avoids the already refuted universal renewal claim. In particular
[8,39] violates the mass floor, and [8q+2,8,39] is not a two-run
section. The arithmetic domain is selected from experiments, not
asserted to be the maximal safe set.

## Closed branches

Exact positive unary block normalizer: from left A,1^(2q) at reset and
right R, q reset/transfer pairs followed by a reset with padded second
digit zero give blank left and A+q :: boost(q+1,R), where boost adds
3 times its parameter to the right head, creating it if needed. If
the unary length is 2q+1, an additional pair using a padded third zero
gives A+q :: boost(q+2,R). These are timed LiveAt theorems.

* n=4q+1: output [m-1+q,3(q+2)].
* n=4q+3: output [m+q,3(q+2)].
* n=2h,m=4u (h,u>0): the two even sweeps and reset/transfer give
  left 4,1^(2u-1),0,1^h at blank reset. The first u-1 pairs and
  one final pair using the separator zero produce u+3,1^h and
  singleton right 3u. Finishing gives [u+3+floor(h/2),
  3(u+ceil(h/2)+1)].

All three formulas preserve P by linear integer arithmetic. The first
two increase mass by 4 and 3 respectively; the third increases mass
by 6 (h even) or 7 (h odd). Thus there is no need to reason about
the fine-grained spacing invariant in these branches. H081PairReturn.lean
formalizes the branches; H081BalancedRoot.lean states the sole residual
obligation, n even and m not divisible by four. Odd-pair source closure
was accepted at 9bedd7cba436301bc197b412acc29eda62c4125e, run 47017206094;
double-even and root adapter both accepted in run 47018476055.

## Further exact reductions for bottom 1 modulo 4

For n=2h and m=4u+1, u>=1, the odd terminal sweep and fixed reset/inner
sequence give 1^(2u),0,1^h at reset with right [2,3]. Erasing the zero
with u paired contractions gives u,1^h with right [2+3u,3].
The unary normalizer then yields a depth-three section

    [A,3A+d,3], A=u+floor(h/2),
    d=5 if h even, d=8 if h odd.

The output mass is at least the input mass. If A is odd this triple
reduces directly to a pair by the arbitrary-tail odd-first theorem:
A=4q+1 gives [13q+d+2,3(q+3)], A=4q+3 gives
[13q+d+9,3(q+3)]. Both are in P whenever the triple has mass >=100
and 5<=d<=8. Thus the original m=1 mod4 case with A odd is closed.

If h even, d=5 and A=4v, the first two sweeps on [4v,12v+5,3]
give positive head 2 followed by 1^(6v+3),0,1^(2v).
Erasing the separator and finishing gives [4v+3,12v+9], in P.
If A=2s with s odd and d=5, the separator instead exposes
left 1^s and right [C,3(C-1)], C=(3s+7)/2.
This leads to the remaining structured depth-three cases; do not
assume universal arbitrary-stack closure. H081HardOne.lean prefix and odd triple transition theorems accepted
in run 47018490128; their composed P-to-P theorem and refined residual adapter both
passed source closure (47018745157 and 47018799699). The remaining
closure is ResidualBalancedClosure: n even, m%4!=0, and either
m%4!=1 or ((m-1)/4+n/4) even. The explicit rooted implication
never_of_residual_balanced_closure simply composes these accepted
results with the earlier accepted authentic-root adapter.

## Positive fold and bounded mass

H081OddBurst.lean formally removes a new 2 inserted by an odd inner
sweep from phase one with left head 1, in one composed burst, with
arbitrary remaining left/right suffixes. The exact odd-sweep contraction
was accepted in run 47016157633. H081PositiveFold.lean (accepted run 47018482847) implements
the full positive normalizer as a recursive fold on 1/2 flags.
At a positive reset head A, second digit 1 with third c removes the
two digits and replaces A by A+c, boosting the right head by 3.
Second digit 2 emits A to the right and takes the third digit as
the new head. The special last-2 case takes 44+7A primitive steps
to output [A+3]++boost(2,R). No phase-one exposure until completion.
In particular the fold is sensitive only to the 2s at even indices
of the positive word, giving an exact structural handle on new
internal runs in the hard normalized branches.

H081Potential.lean (accepted run 47015097315) proves nondecreasing
mass V=sum(R)+2*number of positive nonleading left digits plus leading
left digit outside phase one; strictly increases upon entering phase
one. H081Plateau.lean (accepted run 47017876449) shows that the
lexicographic pair (phase-one remaining right depth+1 or 0,
2*left length+3*[gap=2]) decreases on every mass-preserving defined
extended macro. Any infinite defined macro path therefore has
unbounded V. This is not a totality proof, but rules out bounded-mass
infinite behavior and gives a useful descent theorem for plateaus.

## Finite evidence and its limits

pair_renewal.cjs preserves the exact RLE episode simulator; default
census uses n<=800,m<=1500, the inequalities above, and stops at
the next blank-left depth-two section or the known pump. Earlier
finite execution of the same transition/episode equations covered
251,681 such seeds, without gap escape, intermediate blank-left
internal run <9, or 201 reset. It is not a proof of the conjecture.
SpacingThreat does occur on synthetic seeds (e.g. m=18,39 in
the smaller census), yet those episodes can finish safely: requiring
its exclusion in every candidate pair episode is too strong.
The scanner records first unsafe/spacing/small-internal observations,
not just successful endpoints, and distinguishes gap escape from halt.
The extra safe-integer and primitive-cost instrumentation in this
committed version is new; exact large-n claims depend on integer bounds.

A deeper synthetic experiment with 50,000 seeded inputs of depth
3..100, all interior runs >=9, had 34 pump hits and one 201 reset
before a safe depth-two return. Thus the crude general large-interior
invariant is also insufficient. Counterexample:
[32,11,16,38,11,35,24,32,11,17,22,13,31,30,19,28,28,27,34,23,36,19,38,35,38,17,18,25,24,21,36,27].
At macro 904 its reset left is [2,0,1], gap3, right
[246,251,36,19,38,35,38,17,18,25,24,21,36,27]; it later returns
[233,699]. Likewise first-renewal preservation of interior >=9 fails
even on [76,24,47,15] -> [19,58,4,75,42]. The domain must retain
arithmetic relationships between runs, not merely lower bounds.

## Next mathematical work

Use normalized scalar descent from MARKED_ZERO.md, but retain the
positive-word fold rather than discard the emitted right-stack sizes.
The hard branches are governed by a finite sequence of contracting
parameters C'=(3C+d)/4, then a positive fold with marked unary blocks.
Prove a quantitative relationship on the generated run stack that
allows the return to depth two, or find a genuine counterexample to P.
The bound floor, plus exact parity branches and verified mass
monotonicity, are intended to prevent reliance on empirical long-prefix
survival. This dossier does not claim a completed H081 decision or
any Canonical37 decrement.


### Source-accepted closure: even bottom m=14 mod 16

Let n=2h, m=16q-2, h,q>=1, m divisible3. Two even sweeps,
reset 00 and transfer 3 yield left 4,1^(8q-2),0,1^h at blank reset.
The 4q-1 paired contractions give head 4q+3 and singleton right
3(4q-1). The next reset exposes left 1^h, phase1, right
[4q+3,12q] (since 3*(4q-1)+3=12q). Apply the accepted arbitrary-tail
odd burst for n=4q+3, with second run 12q: it gives reset head
13q+1 followed by 1^(h-1), singleton right 3(q+1).
Finishing the unary block gives the pair

    a=13q+1+floor((h-1)/2)
    b=3(q+2+ceil((h-1)/2)).

Both are positive and b divisible3. Direct comparison gives
b<=3a+9 and 3a<=13b+9. Output mass increases by 7 if h odd,
8 if h even; thus the mass floor is preserved. This closes the
whole m=14 mod16 branch. H081HardFourteen.lean contains the exact timed
composition, with the generic even-bottom-two prefix. The theorem and
refined residual adapter were accepted in source closure 47031101565
at 9066a7d9cea15512c3ac60d5845d453b45bcc346.

### Further source-accepted hard branches (2026-12-03)

* H081HardSix.lean, same accepted run 47031101565, proves the generic odd-first triple return [v,B,C] -> [B-1+floor(v/4)+[v mod 4=3], C+3(floor(v/4)+2)]. For even n, m=16q+6, put v=floor(n/4), delta=[n mod4=2]. The exact prefix reaches [v,13q+6+3(v+delta),3(q+2)]. If v is odd the generic triple return closes P by omega.
* H081HardTriple.lean, accepted run 47031725334 at 1b1b6d4ac5f7042ca40b2e317bd24407fcef908f, proves the generic even-first middle-one-mod-four triple prefix [2h+2,4q+1,c+1] -> (c+q,1^(h+1); gap3; [3(q+1)]). This closes the whole normalized [4v,12v+5,3] family of mass >=100, to [4v+3,12v+9], and therefore even n divisible4, m=1 mod4, A=(m-1)/4+n/4=0 mod4. The strongest conditional interface is now never_of_residual_triple, with ResidualBalancedClosureTriple excluding all of these branches.

The new exact symbolic arithmetic search in AFFINE_RETURN.md and affine_return.cjs explores whole infinite residue cylinders, with no numerical sampling. At depth 16 it establishes symbolic returns on 1854 leaves, dyadic weight 62623/65536; 2583 parity-cutoff and 37 boundary leaves remain. Formal certificate checking is in progress. This weight is neither an orbit probability nor a completed closure. No Canonical37 decrement.

### Additional accepted branch and unbounded carrier method
H081HardSixEven.lean accepted 47034394721: if n even,m%16=6,v=n/4 even and B=13*(m/16)+6+3*(v+n%4/2) ≡1 mod4, the normalized [v,B,C] returns by the generic even-first/middle-one theorem to [C-1+B/4+v/4,3*(B/4+v/4+2+v%4/2)], C=3*(m/16+2). The arithmetic cone is preserved. See CARRIER_CLOSURE.md for formal unbounded descent and absorbed/single-emission return families. See AFFINE_RETURN.md for the new sound certificate checker and adaptive symbolic partition. H081ResidualCombined.lean combines the modular and affine reductions; accepted CI 47037386558 (e46a83e357d843a5337da212ac7f0a8f6a25125e). Use never_of_modular_affine_uncovered as the strongest conditional interface. The full remaining closure is not proved.
