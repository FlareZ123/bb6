# Double-ray collision and the unbounded outer region at depth three

**Exact canonical-map theorem with executable finite-language certificate; the six standard variants now have source-accepted counted double-ray block and terminal-family proofs.** This closes the unbounded outer-counter part of the clean depth-three first-phase classification for all nine literal alternating-gap machines. It exposes three additional correlated, unbounded halt families specific to 0RB and 1LA. The theorem concerns prepared section words, not authentic blank ancestry; no new Cover or authentic-root decision is claimed. The full nine-variant residual partition remains paper-level.

## 1. Complete double-ray wrapper classification

Write W(B,L) = 20 3^B 20 3^L 20 for natural B,L. Ignore any initial leading run of 3, using the exact leading transport theorem of [nested-odd.md](nested-odd.md) and its all-nine extensions. Before the next even output, the outcome is one of F1, an infinite odd ray, or a finite first even.

For L>=2 the inner word 20 3^L20 follows the common five-return law. Its leading run lengths at successive boundaries are 0,1,2,3,4,6, and the final normalized word is 20 3^(L-2)20. Its signed before-step deficits at j=0..4 are 1,3,5,7,9; the endpoint needs B>=9 as well. Hence when B>=9 and L>=2, the signed lift of [BorrowedCounters.md](BorrowedCounters.md) gives exactly 25 successful odd returns

    W(B,L) -> 3^30 W(B-9,L-2).

No F0 or F1 occurs in these 25 returns. Iterating k=min(floor(B/9),floor(L/2)) yields an equivalent normalized first-phase problem with b=B-9k, l=L-2k and b<9 or l<2. The endpoint leading run is 30k.

If l<2 and b>=17, the normalized inner suffix has a finite even event after at most six odd returns, from the explicit traces in [DepthTwoFirstPhase.md](DepthTwoFirstPhase.md). Each odd return adds at least one leading 3 by [InverseEven.md](InverseEven.md), so its signed budget is at most 2*6+1=13. Thus b>=17 guarantees a finite even by the signed lifting theorem. (17 is a conservative threshold.)

It remains to classify the regular language b=0..8, arbitrary l, or b=9..16 and l=0,1. The exact results are:

| Variant | F1 cells (b,l) | Infinite-ray cells (b,l) |
|---|---|---|
| Seven non-LC | (1,0) | (2,any), (5,>=1) |
| 1LC | (1,0),(3,1),(7,1),(8,1) | (2,any),(5,>=1),(8,>=2) |
| 0LC | (1,0),(3,1),(3,3),(7,1),(7,3),(8,1) | (2,any),(5,>=1) |

All other residual pairs have a finite first even. The [driver](double-ray-wrapper.js) and [full certificate](double-ray-wrapper-certificate.json) reproduce this exact partition. The driver propagates the normalized odd image over the exact alphabet 0..15 and removes two disjoint known terminal languages at each layer: singleton 20 (infinite odd ray), and 20 3*20 (finite first even, since its 5-return blocks subtract 2 from the counter until one of the explicit finite residuals 2020 or 20320). Both terminal languages are justified independently of the finite computation. All nine languages exhaust in 35 rounds. Backward propagation of the exact F1 language and ray preimages then classifies the entire input language. The largest forward DFA has 28 states, largest backward DFA 22. The unary parameter walks check eventual period one; star cells are exact infinite intervals. Unspecified outcomes are finite even, not unknown, since every nonterminal word has a uniquely determined halt/even/odd event and the finite propagation exhausts. No truncation or saturation of gap symbols is used.

### Exact primitive clock and a nonregularity theorem

For the six standard variants, write W(B,L) as above. From 3^n W(b+9k,l+2k), exactly 25k odd returns lead to 3^(n+30k) W(b,l) with primitive cost

    3985 k² + k(250 n + 50 b + 10 l + 744).

For b=1,l=0 the residual five odd returns cost 303 before the leading-run surcharge; the final F1 query costs 31 before surcharge. Thus 3^n W(9k+1,2k) has 25k+5 successful odd returns then halts, at exact total primitive count

    3985 k² + 2414 k + 250 n k + 54 n + 334.

Conversely, 3^n W(9k+1,2k+l+2) has 25k+5 successful odd returns then its first even return, with endpoint W(n+30k+8,l) and exact total cost

    3985 k² + 2614 k + 250 n k + 60 n + 10 l k + 410.

These identities and the absence of earlier even outputs are proved by OddTrace and CreditTrace in [GapBorrow.lean](GapBorrow.lean), accepted [run 47300760916](https://github.com/FlareZ123/bb6/actions/runs/47300760916), and [GapObstruction.lean](GapObstruction.lean), accepted [run 47301419777](https://github.com/FlareZ123/bb6/actions/runs/47301419777). Counts include all successful primitive transitions and exclude the undefined F1 instruction.

**No finite-state exact first-phase classifier exists.** For i<j, take prefixes P_i=20 3^(9i+1)20 and P_j=20 3^(9j+1)20, and append the common suffix 3^(2j)20. P_j with this suffix is a diagonal halt; P_i with it is an off-diagonal first-even (surplus 2(j-i)≥2). Thus P_i and P_j must have distinct states in every DFA accepting every prepared first-halt and rejecting every prepared first-even configuration. Infinitely many such prefixes contradict finite state cardinality, without any bound on counter sizes. The formal theorem no_first_phase_DFA in [GapDFAObstruction.lean](GapDFAObstruction.lean) is source accepted in [run 47301948826](https://github.com/FlareZ123/bb6/actions/runs/47301948826). This is a genuine obstruction to unrestricted regular first-phase classification, not a proof against a regular inductive invariant restricted to the authentic root. A correlation-sensitive counter relation, e.g. 2(B−1)=9L, is a natural next abstraction.

## 2. Depth-three clean words with large outer counter

Let E(m,x,y,z)=20 3^m 4 3^x 4 3^y 4 3^z 2. Define variant-specific cutoffs M=301 for 0RA,1RA,0RE,1LB,0LE,0LC; M=304 for 1LC; M=471 for 0RB,1LA. Assume m>M. The complete classification in this region is as follows.

* For x<=87, E(m,x,y,z) halts in its first phase **iff** the depth-two child E(x,y,z) halts in its first phase. Otherwise the outer word first reaches an even output, even if the child has an infinite odd phase.
* For x>=88, if the depth-one word E(y,z) has finite first even, the outer word also first reaches even.
* The remaining x>=88 cases are exactly three shallow ray cases, listed below. Compute B=m-beta, L=x-lambda. Use the complete double-ray theorem in section 1. Since these are non-LC variants, the only halting case is b=1,l=0 after simultaneous depletion.

| F0 | (y,z) | beta | lambda | Unbounded halting family |
|---|---|---:|---:|---|
| 0RB | (8,0) | 227 | 45 | m=228+9k, x=45+2k |
| 1LA | (5,1) | 155 | 30 | m=156+9k, x=30+2k |
| 1LA | (7,0) | 191 | 37 | m=192+9k, x=37+2k |

Here k is natural and the initial m>M, x>=88 guards must still hold. The ray conditions are b=2 with arbitrary l, or b=5 with l>=1; all other cases first reach even. Equivalently, writing q=floor(B/9), the ray cases are B mod 9=2 and L>=2q, or B mod 9=5 and L>=2q+1. These exact correlated families are not a rectangular threshold exception. In particular no condition of the form "both first counters are sufficiently large" can by itself guarantee first-even safety for 0RB or 1LA.

### Proof of the large-outer partition

Let V=4 3^x 4 3^y 4 3^z2. Its first return is 3 E(x,y,z), odd. If x<=87, the [depth-two exact finite partition](DepthTwoFirstPhase.md) gives at most R-1 odd returns of the child before a terminal query/return or ray, where R is its number of nonempty propagation layers (149,151,235 by variant). Thus V has at most R odd returns before its terminal event or entry to a ray. Every leading run grows by at least one per odd return, so its signed budget is at most 2R+1. The stated m>M exceeds that budget. If the child halts or reaches even, the outer signed terminal law gives the same event. If the child enters an odd ray, the outer word becomes 3^n 20 3^B20 with B>=1; section 1's single-wrapper argument gives a finite even. This proves the first case without any bound on y,z.

For x>=88 put U=4 3^y 4 3^z2. By [ShallowFirstPhase.md](ShallowFirstPhase.md), the first phase of U is either finite even with at most 29 odd returns, or one of the three exact ray prefixes. In the finite-even case x>=88 is sufficient to lift U's whole phase. The initial 4 wrapper gives V at most 5*29+4=149 odd returns before even, so m>M is sufficient to lift that entire V phase. No halt is possible.

For a shallow ray, write r=1+r_E and ell=1+n_E, where (r_E,n_E) are the exact odd count and leading exponent of the ray entry of E(y,z), recorded in ShallowFirstPhase. After the initial 4 return and r lifted five-blocks, V has executed a=1+5r odd returns and reached 3^(1+6r)20 3^L20 with L=x-3r+ell. Because r<=25 and x>=88, every signed requirement for this first lift holds. Since a<=126 and m>M>=471 for these two variants, the outer lift through these a odd returns also holds (budget <=2a+1). Its endpoint is 3^(6a) W(B,L) with B=m-3a+(1+6r)=m-2-9r. The shallow ray data are (r,ell)=(25,30),(17,21),(21,26), yielding the displayed beta=2+9r and lambda=3r-ell. The double-ray theorem now applies. Its common halt cell b=1,l=0 is equivalent to B=9k+1 and L=2k for k>=0; the simultaneous-reduction minimum is indeed k in that case. Its two ray cells give the equivalent modular inequalities above. This completes the proof for arbitrary natural x,y,z and m>M.

## Scope and next obstruction

The bounded outer region m<=M has a separate exact regular-language classifier [depth-three-first-phase.js](depth-three-first-phase.js). All nine bounded receipts are now complete, using absorption of the independently safe single-wrapper family. Together with this theorem they give the [complete depth-three first-phase partition](DepthThreeFirstPhase.md). The new families have a linear correlation between two independently large counters, so an ordinary rectangular truncation or an unconstrained regular abstraction may lose the essential relationship. To advance the actual machine decision, exclude these correlated halt families and all depth-three bounded/child-lifted halt cells from authentic even ancestry, then deal with greater depth and dirty configurations. The source machine has not been decided by this analysis.
