# H023: gate mass and bounded historical-atlas obstruction

**Scope (superseded for phase termination by [NestedPhaseTermination](NestedPhaseTermination.md)).** The following exact mass laws and bounded-atlas theorem remain valid, but the newer chronological replay theorem removes the bounded-depth hypothesis. Any infinite chain of admissible nested large E gates (C/E/T contacts only, no intervening distinguished or ordinary-unary return) must request unbounded historical depths, unless a T self-contact or an already available future-frame certificate establishes nonhalting. In particular a chain confined to any fixed historical atlas cannot be an unresolved infinite computation. The arithmetic core, including the arbitrary-base lacunary obstruction, is kernel checked in [GateMass.lean](GateMass.lean), Lean 4.36.0-rc2 with standard axioms only. Transfer from the H023 original-table grammar uses the existing local source identities, not a new fully checked blank-source path. No authentic machine decision or global Cover follows.

## Exact mass equations

Use [AdmissibleFrontier](AdmissibleFrontier.md) and [TContactLoop](TContactLoop.md). A large gate E(z,k) has eligible depth d=z-3, k even, and scale N=(3z+2k)/2. Set M=N-d, so 2M=2k+d+9. Define counter mass A=j+p+r+1 and counter scale L=p+3r+2, where the counter terminal length is 2r+1.

An ordinary counter round preserves A and L. One full reset (j,p,r) -> (j-2r-1,1,p+3r+1) increases A by one and triples L. After e full resets the mass is A+e and the scale L*3^e. This holds for arbitrary initial p, not just distinguished counters with p=1.

For a C contact at depth d, the old right word is 0 U(pc,2r+1), the historical right frontier W satisfies W+d=2pc+2r+2, and the receiving counter is (k-3,pc+2,r). For Eexpand, W+d=2P+4 and the counter is (k-2,1,P+1). For Ezero, W+d=2q+2r+4 and the counter is (k-2,q+2,r). In all three cases

    2 A + 11 = 2 M + W.

If the final counter low boundary is even j=2h and leads via Z/T/I to another large gate, the new parameters are k'=p+3h+5, d'=2r-2h-5 (using the terminal counter parameters). Its scale is exactly the terminal L and its mass is A_terminal+6. Therefore every nested C/E redirection satisfies

    N' = L_initial * 3^e,
    M' = M + (W+1)/2 + e.

The base L_initial depends only on the historical contact, not on the incoming gate tail k. Its three values are pc+3r+4, 3P+6, q+3r+4 respectively. These equations do not require a fixed reset level or a fixed historical block.

For a T contact with even q and terminal length m, the subsequent T->I and internal gate give d'=m-4, k'=k+P+q+3. Here W+d=2P+5+2q+m, whence

    M' = M + (W-3)/2.

All authentic historical W in this reflected S-coordinate are at least 10: the right frontier of S is 10, the successful D-section virtual right frontier is nondecreasing (see [FrontierMonotonicity](FrontierMonotonicity.md)), and the displayed historical first-contact words have the same or increased right frontier as their preceding D root. Thus every such nested redirection increases M by a positive integer. This uses admissible historical records, not arbitrary synthetic W.

## A bounded-depth chain must exit or certify a loop

Fix a depth cap D. Historical contacts at depths <=D are immutable and finite. Take Lmax>=1 bounding all the C/E bases in that atlas, U bounding (W+1)/2 for all of its relevant contacts, and R=floor(D/4). If there are no C/E contacts use Lmax=1.

A T redirection strictly descends in eligible depth unless its next depth equals the old one (T self-contact certificate), or the historical T gate itself lies beyond the visited frontier (future-frame certificate). This is the chronological restriction in TContactLoop. Thus in an unresolved gate-only chain there are at most R consecutive T redirects. An infinite bounded-depth chain would have infinitely many C/E outputs.

Let a and b be two successive C/E output scales, with exponents e1,e2 and bases b1,b2<=Lmax. Between these outputs the mass increases positively, by at most (R+1)U+e2. Both output depths are <=D, so with B=D+(R+1)U,

    |b-a| <= B+e2.

Choose H with B+H>=1 and 3^H > 2 Lmax (B+H). Such an H exists and the inequality holds at every e>=H, by induction. It can be found by multiplying a running power of three until the test holds. The Lean proof also gives the conservative explicit choice H=2*(2*Lmax+B+1).

If e2>=H, put C=B+e2. Since b>=3^e2>2 Lmax C and a>=b-C, both 3^e2>C and a>Lmax C. But a=b1*3^e1<=Lmax*3^e1, so 3^e1>C as well. The integer difference b-a is divisible by 3^min(e1,e2)>C. With |b-a|<=C it must be zero. **Adjacent high-exponent outputs have the same scale even when their bases differ.**

Every gate increases M by at least one; therefore every infinite chain with d<=D has N=M+d tending to infinity. In particular eventually all C/E exponents satisfy e>=H, because their bases are bounded. The output scale is then constant forever. But M increases and 0<=d<=D, so at most D further unit mass increments can occur before that constant scale becomes impossible. This is a contradiction.

The full arithmetic obstruction is `H023.GateMass.no_infinite_bounded_outputs`, which allows arbitrary base changes, reset counts, and intervening T redirects. The proof is not a finite trajectory test and does not rely on presumed equidistribution.

## Research use

A nested gate evaluator confined to an already built atlas has a mathematically terminating classification task: it must exit the nested C/E/T phase, query beyond the cap, hit a small/legacy/B case, or exhibit a T/future-frame certificate. An infinite unresolved chain would have to consult arbitrarily deep records rather than reuse only a fixed prefix. The gate mass equations also give exact cheap consistency checks for future accelerated transitions and isolate scale changes from the historical base.

This does **not** show that the authentic chain stays in a fixed atlas, that all nested phases return to distinguished counters, or that B contacts are impossible. The newer [nested-phase termination theorem](NestedPhaseTermination.md) precludes the unbounded newly generated record escape by chronological replay and mantissa descent. The actual distinguished-return safety problem, source path and shared repository semantic bridge remain open.

## Verification

The standalone arithmetic module (Std only) compiled locally with Lean 4.36.0-rc2, compiler commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a. Exact Git blob ae9eaa4628466375f815f92e6b5f33327b31defd; SHA-256 9fd1f89509edb1cbd5bbcf514662e2706d84303a73e7d09c30e1363586b129e7. All 13 printed axiom reports contain only propext, Quot.sound and optionally Classical.choice. No sorry or native oracle. Source-to-grammar composition in this note is a paper argument using previously checked local identities; no repository CI acceptance claimed.
