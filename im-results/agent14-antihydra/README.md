# Antihydra: exact odd-block reduction and Raw8 leaf routing

**Status:** unresolved BB(6) machine. This dossier records exact reductions and routing facts; it does not establish halting or nonhalting and does not determine BB(6).

## Machine and established reductions

The machine is

1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA

The established blank-tape arithmetic model is

\[
a_0=8,\qquad b_0=0,\qquad
a_{n+1}=\lfloor 3a_n/2\rfloor=a_n+\lfloor a_n/2\rfloor,
\]
with credit increasing by 2 on an even state and decreasing by 1 on an odd state. In this shifted zero-based credit convention, the machine halts exactly when some credit is -1. Equivalently, in the upstream Aiter convention the machine reaches credit 0 while its current first component is odd; the two conventions differ by processing that current odd term once more.

Sources already formalize the machine-to-arithmetic bridge; do not rebuild it without finding a defect:

- The [official bbchallenge Antihydra page](https://bbchallenge.org/antihydra), [Busy Beaver Wiki analysis](https://wiki.bbchallenge.org/wiki/Antihydra), and [OEIS A385902](https://oeis.org/A385902) describe the recurrence and balance sequence.
- [rwst/Antihydra-Basics](https://github.com/rwst/Antihydra-Basics) is CC0 and proves the original machine-to-recurrence equivalence, including the Diter floor representation.
- At pinned upstream Cryptids commit c86f15861709b76042998c5211c7b2f83991621b, module BusyBeaver/BB6/M_1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_HHH0RA.lean formalizes a closed pattern family P(a,b,c) and a Collatz-like acceleration. The start is P(0,3,1); its rules reduce b by 2 while increasing c by 3, then use the b=0,1,2 cases. The theorem CollatzHalts equates machine halting with the accelerated process reaching P(0,2,c). This is a rigorous reduction, not a nonhalting theorem. The README explicitly warns that property tags such as IsClosedPatternSet and HasCollatzReduction do not themselves record a halt/nonhalt verdict.

The [Palomar Antihydra result](https://github.com/ehrlich-b/palomar/tree/main/antihydra) proves that no semilinear/Presburger set containing the initial state is closed under every successful successor. This rules out a common invariant strategy, not nonhalting. The valuation-based block representation below is genuinely non-Presburger and is consistent with that obstruction.

## Quantitative obstruction to residue-saturated safety sets

[ResidueBarriers.lean](ResidueBarriers.lean) proves that for every modulus M=2^r u with u odd, residue a, and n>0, there is an x congruent to a modulo M in [a+M 2^n,a+2M 2^n) which reaches credit -1 within r+n rounds from every starting credit 0<=b<n-2r. The formal corollary excludes any safe set that fills that interval and residue with such low credits. In particular a safety invariant cannot fill a fixed arithmetic progression at all sufficiently large x with credit at most c log2(x)+C when c<1. This restricts a class of non-Presburger approaches without ruling out sparse or seed-specific barriers. See [the proof and scope](ResidueBarriers.md). Lean 4.36.0-rc2 checks both theorems with only the standard axioms. This does not settle the seed (8,0).

## Rational-base 3/2 minimal-word connection

Put
\[
d_n=a_n-1=\operatorname{Diter}(n,7),\qquad w_n=d_n\bmod 2,
\qquad S_n=\sum_{j<n}w_j.
\]
The seed expansion of 7 in rational base 3/2 is 2122. If a current integer is x, appending a digit e gives the next integer
\[
x'=(3x+e)/2.
\]
For e in {0,1,2}, integrality is equivalent to e≡x (mod 2), so the smallest allowed digit is exactly x mod 2. Thus the infinite word
\[
2122\,w_0w_1w_2\cdots
\]
is the minimal rational-base 3/2 word with seed 2122. In particular, the Antihydra parity orbit is not merely analogous to a rational-base word: it is exactly that minimal word.

The formal file [RationalBaseMinimalWord.lean](RationalBaseMinimalWord.lean), checked locally with Lean 4.36.0-rc2, proves the seed value, the minimal-digit extension rule, and that every finite prefix evaluates to d_n. It also proves the exact credit identity
\[
B_n=3S_n-n.
\]

**Indexing matters.** In the upstream Aiter index i, set n=i+1. The machine halts exactly when
\[
n\equiv0\pmod3,\qquad S_n=n/3,\qquad w_n=0.
\]
This is the same condition as the source theorem Aiter_8_2_halt_iff_Diter_7_halt: Diter(n,7) is even, i≡2 mod 3, and the first n minimal-word digits contain n/3 ones. The upstream side condition Diter(n,7)≥5 is automatic since d_n≥7. In the local one-step-ahead credit convention, the same event is B_{n+1}=-1 with w_n=0. The Lean theorem haltPredicate_iff proves this equivalence and avoids an off-by-one ambiguity.

This changes the arithmetic target into a precise prefix-discrepancy problem:
\[
\boxed{\text{prove }3S_n-n>0
\text{ whenever }n>0\text{ and }w_n=0.}
\]
A zero balance at a zero digit is exactly the halt; if balance ever became negative, it would first have crossed zero on such a digit.

### External number-theory context

- Andrieu, Eliahou and Vivion, [A Normality Conjecture on Rational Base Number Systems](https://arxiv.org/abs/2510.11723) (2025), conjecture that every minimal and maximal rational-base word is normal. Their conjecture applies to the seed-2122 word and predicts asymptotic one-density 1/2. This is useful context, but normality alone does not exclude an exceptional finite prefix with one-density exactly 1/3.
- Ralf Stephan, [Transcendence Criteria for the Minimal Word of the Rational Base 3/2](https://arxiv.org/abs/2609.19007) (2026), studies the same ceiling-3/2 orbit for general positive integer seeds. For seed 7, its word is w and its 2-adic value is
  \[
  \sum_{j\ge0}w_j(2/3)^j=-21\quad\text{in }\mathbb Q_2.
  \]
  The paper gives nonperiodicity/complexity and transcendence criteria, but these do not supply the required unweighted prefix Hamming-weight bound. In particular, do not mistake a complexity lower bound or nonperiodicity for a discrepancy theorem.

### Exact single-orbit form and the rational-base normality conjecture

Let
\[
A_n:=a(n)=T_{3/2}^{\,n}(8),\qquad T_{3/2}(x)=\left\lfloor\frac{3x}{2}\right\rfloor.
\]
The formal complement identity says that the minimal-word digit is
\[
w_n=1\quad\Longleftrightarrow\quad A_n\equiv0\pmod2.
\]
Thus \(S_n\) is exactly the number of even terms among
\(A_0,\ldots,A_{n-1}\), and the credit is
\[
B_n=3S_n-n.
\]
The exact all-prefix criterion is therefore
\[
\boxed{\text{Antihydra never halts}
\quad\Longleftrightarrow\quad
\forall n,\ n\leq3S_n
\quad\Longleftrightarrow\quad
S_n\geq\lceil n/3\rceil.}
\]
This equivalence is now formalized as no_halt_iff_prefix_weight in
[RationalBaseMinimalWord.lean](RationalBaseMinimalWord.lean).
It is stronger and cleaner than checking only the balance at selected zero digits.

The connection to Andrieu–Eliahou–Vivion is especially precise. Their Conjecture 1.6 asks for equidistribution of every orbit of
\(T_{p/q}(x)=\lfloor px/q\rfloor\) modulo every \(q^k\); Theorem 1.7 proves this equivalent to their minimal-word normality Conjecture 1.2. The single instance \((p,q,x_0,k)=(3,2,8,1)\) would give
\[
\frac{S_n}{n}\longrightarrow\frac12,
\]
which is asymptotically stronger than the required one-sided threshold \(1/3\). However, asymptotic density alone only gives eventual prefix safety. A complete Antihydra proof still needs an effective cutoff \(N\), together with exact verification of every prefix below \(N\). A weaker sufficient research target than full normality is
\[
\liminf_{n\to\infty}\frac{S_n}{n}>\frac13
\]
plus that finite-prefix check. The paper's related 4/3 termination conjecture asks only that both digits occur; that qualitative property is far weaker than this quantitative prefix bound.

The next mathematical step is therefore not another finite parity sweep: it is a proof (or a counterexample) for the one-sided prefix inequality above, potentially using the 2-adic expansion of -21 together with a quantitative real/2-adic argument.

## New exact variable-length odd-block theorem

Write T(x)=x+floor(x/2). Let an odd block start at

\[
x=1+2^V m,\qquad m\text{ odd},
\]
and suppose its odd-run endpoint factors as

\[
1+3^V m=2^k z,\qquad z\text{ odd}.
\]

Then the exact intermediate states are

\[
T^t(x)=1+3^t2^{V-t}m\quad(0\le t\le V),
\]
\[
T^s(1+3^Vm)=3^s2^{k-s}z\quad(0\le s\le k),
\]
so the next odd state is x'=3^kz. The first V transitions are odd and each cost one credit; the next k transitions are even and each add two credits.

For starting credit b, the block-end credit is exactly

\[
b'=b-V+2k.
\]

More strongly, the block is safe if and only if b is at least V. If b<V, the first b+1 odd transitions reach credit -1; if b≥V, every prefix credit in the block is nonnegative. Thus the local block-halting question is completely settled.

This is formalized in OddBlocks.lean, checked with Lean 4.36.0-rc2. The axiom reports for the main block, credit, safety, parity, and seed theorems contain only propext and Quot.sound. The theorem seed_first_odd_block proves the actual initial prefix: (8,0) reaches (27,6) after three even transitions, then the first odd block reaches (135,11) and is safe.

## The remaining global return inequality

For successive odd block starts, write

\[
x_j=1+2^{V_j}m_j,\qquad
1+3^{V_j}m_j=2^{k_j}z_j,\qquad
x_{j+1}=3^{k_j}z_j.
\]

The exact credit recurrence is

\[
b_{j+1}=b_j-V_j+2k_j.
\]

Consequently, nonhalting is equivalent to proving the return condition

\[
b_j-V_j+2k_j\ge V_{j+1}
\]

at every block boundary, starting from (x_0,b_0)=(27,6). This is the new mathematical target. The block theorem removes all uncertainty inside each block; only the next valuation V_{j+1}=v_2(x_{j+1}-1) remains to be controlled.

The reproducible script odd_block_sweep.py checks this candidate inequality over finite prefixes. At 20,000 blocks it reports minimum starting surplus b_j-V_j of 5 (at the initial block), maximum V=20, maximum k=15, mean V=1.993950, mean k=1.999450, and a final state of 46,725 bits. This is computational evidence only, not an all-time proof.

## Exact Raw8 hard-root routing

The literal machine is now included in the reproducible hard-root crosswalk. It is a descendant of retained Raw8 parent (manifest index 4), with six retained A/B-fixing permutation witnesses. The first-use path from blank tape is:

A0@0, B0@1, C1@2, C0@3, D0@4, B1@6, E1@7, E0@11, F1@12, A1@13, D1@19.

F0 is the sole halt slot; the last ordinary row is first queried at time 19. The maximum blank-delay surcharge is exactly 0. The crosswalk script and JSON reproduce this row.

This is a routing result, not a machine verdict or a Raw8 parent cover. The exact weighted leaf obligation at champion score B is

\[
\forall n,\quad \operatorname{HaltsAfter}(\text{Antihydra},n)\Rightarrow n+1\le B,
\]

or alternatively a proof that Antihydra never halts. The accepted-parent membership is supplied by p8_mem in HardRootParents.lean. A formal Antihydra-specific FirstHolePath/cover_iff instantiation in HardRootLeaves.lean remains a useful integration task; the current Antihydra first-use path is independently reproduced by the crosswalk script.

## Next research actions

1. Prove or refute the prefix inequality 3S_n-n>0 at every n>0 with w_n=0; use the rational-base minimal-word/2-adic formulation rather than another finite parity sweep.
2. Continue the exact odd-block return inequality b_j-V_j+2k_j≥V_{j+1}; use the valuation return map rather than enlarging finite congruence moduli.
3. Relate the odd-block variables (V_j,k_j,b_j) to the upstream Collatz-like P(a,b,c) acceleration; seek a sparse seed-specific invariant or a sharper return map, taking the quantitative residue obstruction into account.
4. Add the formal Antihydra FirstHolePath and weighted leaf theorem to HardRootLeaves.lean, then integrate its exact obligation into the Raw8 parent cover.
5. Keep finite sweeps and exploratory models in im-results/. No Antihydra halting verdict or BB(6) upper bound is currently established.


### Stronger tree-width candidate

A more concrete route is the seed-specific inequality W_n≥2^{E_n} for the level width and leftmost even-branch count of the rational-base tree. It is checked exactly through 200,000 levels and, if proved, would imply S_n>n/3 for every n≥13. The Lean theorem no_halt_before_13 in RationalBaseMinimalWord.lean already excludes every index n<13 exactly. Thus proving the candidate inequality would close the entire Antihydra nonhalting problem. The definitions, recurrence, finite script, limitations, and failed naive induction are recorded in [TreeWidthBranchCountConjecture.md](TreeWidthBranchCountConjecture.md). This is a conjecture, not a result; root 1 is a counterexample to the universal version.
