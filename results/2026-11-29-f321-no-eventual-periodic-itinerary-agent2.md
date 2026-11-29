# F321: every infinite authentic counter itinerary is aperiodic

**Result (29 November 2026).** For the F321 source counter map, no infinite legal branch itinerary from the authentic seed (1,1) is eventually periodic. The result rules out the entire class of fixed-word repeating macro-growth certificates, including mixed High/Far words of unbounded period. It is **not** a nonhalting proof: a halting trajectory or an infinite aperiodic trajectory is still possible.

The affine recurrence and odd-period obstruction are kernel-checked in [PeriodicGrowth.lean](../im-results/agent2-f321-anchor-chart/PeriodicGrowth.lean), exact local Lean 4.36.0-rc2; the even-period combinatorial argument and full itinerary corollary below are mathematical proofs, not yet fully formalized.

## Coordinates and word matrices

Write X=a+d+5, V=d+3, so 3<=V<=X-2. The exact [source counter](../im-results/agent31-f321-bulk/SourceCounter.lean) gives
- High: (X,V) -> (X+1,2V);
- Far: (X,V) -> (X+6,4V-3X+6).

Encode the chronological word w by H=0 and F=11 in binary. Let h,f count the letters, p=h+2f be the bit length, P=2^p, Q the binary value of the code, and S=h+6f=p+4f. The composite map is

    X' = X+S
    V' = P V - Q X + K,

where K is an integer multiple of 3 and Q is also a multiple of 3. This follows by induction on the word, composing the two displayed maps. In particular, the Q update on prepending F is Q+3P, exactly prepending the bits 11, while prepending H leaves Q unchanged. The source seed V=4 is nonzero mod 3, and every legal branch preserves V!=0 mod 3: H doubles V, F multiplies it by 4 modulo 3, and Equal/Middle reset V to 4 or 5.

## Fixed differences are necessary

Suppose a nonempty w repeats indefinitely, and sample at its cycle boundaries. X_j=X_0+jS and V_j lies between 3 and X_j-2. Set

    D_j = V_(j+1)-V_j
    E_j = (P-1)D_j-QS.

The affine recurrence implies D_(j+1)=P D_j-QS and E_(j+1)=P E_j. Because V_j=O(j), also E_j=O(j). Since P>=2, the only possibility is E_j=0 for all j. Consequently D_j=QS/(P-1) is a constant integer.

An all-H word is impossible because V doubles at each step while X grows by one. An all-F word is impossible because X-V=a+2 quadruples while X increases by six.

## Odd binary period

If p is odd then P=2 mod 3. The equations above give V_(j+1)=2V_j mod 3. Thus D_j=V_j mod 3. Since D_j is constant, V_(j+1)=V_j mod 3, which forces V_j=0 mod 3. This contradicts the seed invariant. The kernel theorem odd_period_impossible is stated for arbitrary affine coefficients satisfying these hypotheses.

## Even binary period: a residue-orbit obstruction

Take a shortest repeating source word with both H and F, cyclically rotated to start with H. The infinite binary code has minimal period p. Indeed any shorter period divides p; each block starts with a zero and every run of ones in that block is even (a run cannot cross its next initial zero). The shorter block would decode to a shorter H/F repeating word.

Reduce Q/(P-1)=b/q to lowest terms. Since the code contains both bits, 0<b<q. The denominator q is odd. The least period of the binary expansion of b/q is the least positive t with 2^t=1 mod q: the long-division remainder returns to b exactly when q divides (2^t-1)b, equivalent by coprimality to q dividing 2^t-1. Conversely a repeated binary block of length t expresses the fraction with denominator 2^t-1. Hence this period is p.

The orbit R={2^i b mod q: 0<=i<p} therefore has exactly p distinct elements, all in {1,...,q-1}. Thus q>=p+1. Integrality of D_j=bS/q gives q|S. For even p, S is even, so the quotient S/q is even. Because both letters occur, S<3p<3q, forcing S/q=2. In particular q=S/2<3p/2.

The two sets R and -R (negatives taken modulo q) must intersect, since both have size p and are subsets of q-1 nonzero residues, with 2p>q-1. Doubling is a permutation modulo odd q. R and -R are its cycles, so the intersection implies R=-R.

A long-division bit is 1 exactly when 2r>q, and 0 when 2r<q (equality is impossible for odd q). Replacing r by q-r exchanges these conditions. Since R=-R, exactly p/2 of the bits in the period are 1. But the code has 2f ones, so 2f=p/2. Therefore S=p+4f=2p. Combining S=2q with S=2p gives q=p, contradicting q>=p+1. This eliminates every mixed even-period word, independently of the seed residue.

## Periods containing a reset

Every source transition increases a+d strictly. Equal and either Middle branch produce second coordinate 1 or 2. If the complete branch sequence repeats a word containing one of these resets, rotate the period to start immediately after that reset. The second coordinate at each period boundary is a fixed c in {1,2}, while the first coordinate tends to infinity by strict rank growth.

Let h be the length of the leading High run before the next non-High branch in the fixed period (possibly zero). For any fixed h, starting with second coordinate c and sufficiently large first coordinate, the first h+1 branches are all High: their second coordinates and the amounts subtracted from the first are fixed constants depending only on c,h. This contradicts the prescribed next non-High letter. Such a period is impossible.

The foregoing cases exhaust all possible eventual periods of an infinite legal source itinerary. The seed congruence carries to any suffix, completing the proof.

## Consequences and next edge

Any successful F321 nonhalting proof must accommodate a genuinely aperiodic branch sequence; it cannot close this root by a repeated fixed source word (even with a growing tape/counter size). This does not exclude variable-length macro schedules, nested recurrences or nonperiodic inductive invariants. In particular, proving that an infinite H/F-only tail must be periodic would now imply that every authentic nonhalting orbit resets infinitely often, but that premise is open.

The source-compatible module exports profile_of_word, path_mod3, affine_delta and odd_period_impossible. Local Lean build used exact SourceCounter blob 588c737aea37e89360cdf4b82d53a812d715d15f, PresburgerPullback blob 07c9daf22e59abcea2d8c47382eab60c5eb91fc8 and PeriodicGrowth blob 5a19ed74d4e5ad9ee3de2bac7ffd067eb91d59e8. All four axiom profiles contain only propext, Quot.sound and (where needed) Classical.choice. No sorryAx. No global Cover reduction claimed.
