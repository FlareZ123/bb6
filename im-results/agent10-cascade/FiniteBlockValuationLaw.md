# Sharp finite-block valuation law for prepared #746 levels

**Status (1 December 2026): new deterministic paper theorem, not an authentic-root invariant.** It uses the original-source-accepted unified arithmetic in [PeriodicReset.lean](PeriodicReset.lean), [AffineSplitSource.lean](AffineSplitSource.lean), and the elementary exact count below. No independence assumption on the actual root is made. The accompanying [exact census](finite_block_valuation_law.mjs) checks the finite-word counting formula against exhaustive prepared integer trajectories.

## 1. Statement

Write (G(k)=8\cdot2^k-2k-3), (Q(k)=16\cdot2^k+2k+5). Sample an odd integer (X_0) uniformly from the entire prepared band
[
  G(k)\le X_0<G(k+1),\qquad k\ge4.
]
There are exactly (N_k=4\cdot2^k-1) such integers. For a virtual reset, even at a fatal input, let (j) be the current level and put
[
 a=v_2(X+Q(j))-1,\qquad X'=\frac{3^a(X+Q(j))}{2^{a+1}}.
]
Away from fatal gates this is precisely the genuine successful reset map. Virtual continuation merely defines a total valuation law; the event of ever using it at a fatal gate is bounded separately. Let (P_{k,r}) be the law of the first (r) virtual valuations, and (Q_r) the product law of (r) independent nonnegative geometric variables with (Pr(a=t)=2^{-(t+1)}).

**Finite word theorem.** For every (r\ge0), every word (w=(a_0,\ldots,a_{r-1})\in\mathbb N^r), and (H(w)=\sum_i(a_i+1)),
[
 \left|P_{k,r}(w)-2^{-H(w)}\right|
 \le \frac{1+r(r+1)/2}{N_k}. \tag{1}
]
The bound does not require (H(w)\le k).

**Sharp entropy horizon.** Fix (0<\varepsilon<1/2). Uniformly over (r\le(1/2-\varepsilon)k), for large (k),
[
 d_{\mathrm{TV}}(P_{k,r},Q_r)
 \le O(k^2)2^{-\varepsilon k}+\exp(-2\varepsilon^2 k/9). \tag{2}
]
The fraction of prepared entries that hit any fatal gate at or before reset (r), or make any even level exit in the first (r) resets, is at most
[
 O(k^3)2^{-\varepsilon k}+\exp(-2\varepsilon^2 k/9). \tag{3}
]
Conversely, uniformly for (r\ge(1/2+\varepsilon)k), the total variation distance tends exponentially to **one**. Thus a prepared-band iid model has a sharp (k/2)-reset entropy threshold (away from the critical window). This is a theorem for an ensemble of prepared states, **not** a probabilistic assertion about the deterministic blank-root itinerary.

## 2. Polynomial number of level itineraries for a fixed word

Extend the forced-valuation reset to real (x\ge G(k)) by setting (j(x)) to the unique level with (G(j)\le x<G(j+1)), and
[
 T_a(x)=\frac{3^a}{2^{a+1}}(x+Q(j(x))).
]
The gate sequence and (Q(j)) are strictly increasing. Hence (T_a) is strictly increasing on its domain, including across jumps. At any source level (j\ge4), (G(j)\ge7\cdot2^j) (use (2j+3\le2^j)), and
[
 24\cdot2^j+2\le x+Q(j)<32\cdot2^j .
]
In particular the next level (j'\) cannot decrease. With \(\lambda=\log_2(3/2)\), it satisfies
[
 a\lambda+\log_2(3/4)<j'-j<a\lambda+\log_2(16/7).
]
Indeed (x'\ge12\cdot2^j(3/2)^a), (x'<16\cdot2^j(3/2)^a), and (7\cdot2^{j'}\le G(j')\le x'<G(j'+1)<16\cdot2^{j'}). The displayed interval has length \(\log_2(64/21)<2\), so for any fixed (a), **across all source levels (j\ge4)** there are at most two consecutive possible increments. Also (0\le j'-j\le a+1): a jump of (a+2) would require (x'\ge7\cdot2^{j+a+2}>16\cdot2^j(3/2)^a).

Now fix the forced word (w). As the real initial coordinate varies in ([G(k),G(k+1))), every successive coordinate (x_i=T_{a_{i-1}}\circ\cdots\circ T_{a_0}(x_0)) is strictly increasing, so every level (j_i) is nondecreasing. All starting levels are (k), and the range of (j_i) has integer width at most (i), by the two-consecutive-increment fact. Hence the joint itinerary ((j_0,\ldots,j_r)) takes at most
[
 L_r=1+\sum_{i=1}^{r}i=1+r(r+1)/2
]
different values, each on one interval of the original band (a possibly degenerate endpoint interval is allowed). To see the count, order the distinct vectors; each change increases at least one coordinate by one, and their total possible increase is at most the sum of widths. The same holds after restricting to the initial odd integers. This polynomial bound, rather than a separate branch choice at each reset, is what permits the sharp entropy horizon.

## 3. One exact dyadic residue per itinerary

On a fixed forced-word itinerary, all levels (j_i) are fixed. Set (H=H(w)), (P=3^{\sum a_i}) and compose the affine maps:
[
 2^H x_r=P x_0+B
]
for a fixed integer (B). The final coordinate is odd integral exactly when
[
 P x_0+B\equiv 2^H\pmod {2^{H+1}}. \tag{4}
]
Since (P) is odd, this is a single residue class modulo (2^{H+1}).

For a nonempty word, (4) is also sufficient for the **entire** virtual word to be the genuine valuation word. The forced forward coordinates are dyadic rationals. The final coordinate is an odd integer; running the forced rational recurrences backward shows that every intermediate coordinate has denominator a power of three. A rational with denominator both a power of two and a power of three is an integer. Backward from the odd final coordinate, the exact identity (2^{a_i+1}x_{i+1}=3^{a_i}(x_i+Q(j_i))) then forces (v_2(x_i+Q(j_i))=a_i+1) and (x_i) odd at each step. Necessity follows immediately by composition. The empty word has probability one.

On an itinerary interval containing (M) consecutive initial odd integers, (4) selects one residue class among their indices modulo (2^H), so the count differs from (M/2^H) by at most one. Sum over the at most (L_r) intervals, whose total count is (N_k). This proves (1).

This argument counts *every* word of arbitrary exponent. There is no assumption that the normalized-height distribution is uniform after conditioning on previous valuations.

## 4. Total variation bound and sharpness

For a fixed length (r\ge1) and integer (B\ge r), the number of valuation words with (H\le B) is \(\binom Br\), by the positive-composition count. Write
[
 E=L_r\binom Br/N_k.
]
Summing (1) on this set gives (\ell^1) error at most (E). On its complement, the two probability masses sum to at most (2Q_r(H>B)+E). Thus
[
 d_{\mathrm{TV}}(P_{k,r},Q_r)\le E+Q_r(H>B),\qquad
 P_{k,r}(H>B)\le E+Q_r(H>B). \tag{5}
]
For (r=0) the claim is immediate.

Under (Q_r), (H) has the distribution of the number of fair Bernoulli trials needed for (r) successes. In particular (Q_r(H>B)=\Pr(\mathrm{Bin}(B,1/2)<r)). Take (B=\lfloor(1-\varepsilon)k\rfloor) and (r\le(1/2-\varepsilon)k). Then (E\le L_r2^B/N_k=O(k^2)2^{-\varepsilon k}), and (B/2-r\ge\varepsilon k/3) for sufficiently large (k). The elementary binomial Chernoff-Hoeffding inequality gives the upper tail bound in (2). For completeness, applying exponential Markov to (exp(-t(S-B/2))) uses (mathbb E\exp(-t(S-B/2))=\cosh(t/2)^B\le\exp(Bt^2/8)); optimize (t=4d/B) for a deviation (d\ge0).

For the converse, the actual virtual law has support on at most (N_k) words, one per initial coordinate. Take (B'=\lfloor(1+\varepsilon)k\rfloor) and (r\ge(1/2+\varepsilon)k). For any set of at most (N_k) words,
[
 Q_r(\text{set})\le Q_r(H<B')+N_k2^{-B'}.
]
The first term is at most (\Pr(\mathrm{Bin}(B',1/2)\ge r)), exponentially small by the same upper-tail calculation, and the second is (O(2^{-\varepsilon k})). The support of (P_{k,r}) therefore witnesses total variation at least one minus exponentially small error. This lower bound does not depend on the machine's specific dynamics, only on the finite amount of input entropy.

## 5. Genuine hazard count

On a fixed length-(i) word and itinerary with (H_i\le B), the compatible initial odd coordinates form a single residue progression of step (2^{H_i+1}) restricted to an interval. Their exact outputs (x_i) form a progression of step (2P\ge2) (or a singleton/empty set). Thus at most one hits the fatal gate (G(j_i)).

For an even level exit, (a_i=0) and (x_{i+1}=(x_i+Q(j_i))/2\ge G(j_i+1)=16\cdot2^{j_i}-v_i), where (v_i=2j_i+5). As (x_i<G(j_i+1)), necessarily
[
 16\cdot2^{j_i}-3v_i\le x_i<16\cdot2^{j_i}-v_i .
]
This interval has length (2v_i), so it contains at most (v_i) points of the output progression. We need not test the next valuation for this upper bound. The level cap gives (j_i\le k+H_i\le k+B), and hence at most (2(k+B)+6) hazardous prepared inputs per itinerary (including the direct gate). This also covers (i=0) with the empty word.

On a full virtual trajectory with (H_r\le B), every prefix satisfies the same bound. Sum the preceding hazard count over lengths (0\le i\le r), over the at most \(\binom Bi\) words with (H_i\le B), and over their at most (L_r) itineraries. The resulting number of hazardous starts is at most
[
 (2(k+B)+6)L_r2^B.
]
All genuine trajectories agree with the virtual extension until their first fatality. Adding the exceptional mass (P_{k,r}(H>B)) from (5) proves (3). The endpoint (i=r) is included in the fatal check; an even exit at that last coordinate is an harmless extra union-bound event.

## 6. Reproduction and limits

Run `node finite_block_valuation_law.mjs` in this directory. The exact test enumerates all 32,695 prepared odd starting coordinates across levels 4–12; the direct virtual trajectory count is compared with the independent forced-word affine interval partition and modular progression count for 984 words (length floor(k/2), total H<=k-1). It checks 2,428 itinerary intervals, maximum 7 in a tested word, and all exact discrepancy inequalities. The maximal observed absolute count discrepancy was 2.001953125 (the actual assertions use integer arithmetic).

The theorem explains both the initial validity and the hard limit of an iid-valuation approximation for this ensemble. It does **not** imply that any particular prepared point, especially the blank-root state at a large level, is typical. Density-zero exceptional sets may contain an entire deterministic trajectory. The new result therefore does not change the accepted finite fatal-index cutoff, give an all-time #746 decision, or supply a Cover. Its main value for further research is a rigorous polynomial itinerary complexity and exact word-counting tool, suitable for estimating bad cylinders or designing root-specific growing-precision certificates without assuming independence past the available entropy.
