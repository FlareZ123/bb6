# F321: exact four-region high guard and radix-four ancestry automaton

**Scope.** This new reduction concerns the complete direct-High/Middle inverse histories of the dangerous family, not the original blank-root verdict. GuardMarkov.lean compiled locally with Lean 4.36.0-rc2, only standard axioms (standalone mathematical module, no fixture imports). Its table, exact guard correction, parity transport, unique radix-four residue and integer counting inequality are kernel-checked. The application to earlier source-frontier theorems, spectral analysis and explicit sharpness family below are paper derivations.

## 1. The high guard is finite-state, exactly

Write Q=2^p q, m=24k+21, D=horizon(k)+5, and R=Q/2^j. At the initial dangerous anchor R=64. An inverse label (c,δ), where c=1 or 2 and δ=0 or 1, uses h=j−δ, H=2^h and B=28(c+3)H. The exact numerical guard is

    Q+56 ≤ B+L,    B+56+3L < 3Q.

With k≥1 and depth less than D, the proved compressed bounds give p≥22k+5, h≥22k+5, and L≤28(m+5). Both Q and H are multiples of G=2^(22k+5), while G>56+3L (elementary induction, with base k=1). Hence whenever Q≠B and 3Q≠B the guard is equivalent to Q<B<3Q. The high-coordinate update is Q'=Q/4+7(c+3)H and the new normalizing exponent is h. Thus R'=2^(δ−2)R+7(c+3).

The four disjoint open regions are I=(112/3,42), II=(42,140/3), III=(140/3,56), IV=(56,70). The starting point is IV. For every point in a region and any of the four labels, neither equality Q=B nor 3Q=B can occur. Direct substitution yields the complete table (dash = rejected):

| R region | (1,0) | (1,1) | (2,0) | (2,1) |
|---|---|---|---|---|
| I | I | III | — | III |
| II | I | III | — | IV |
| III | I | III | III | IV |
| IV | II | — | III | IV |

Every allowed transition stays in one of the open regions, so no boundary equality ever arises. This is an exact high-guard automaton, not an approximation or an empirical quotient. Combined with the exact current low signature, positivity of h and the previously checked smallGuard_iff, it gives all legal inverse candidates for k≥1. Induction uses Ready and bounded_pull from the earlier modules to preserve the scale/divisibility conditions and T≥76. The initial phase2 fails its low signature, so no continued stem begins there; its initial record is still an entry candidate. k=0 may use the old exact high arithmetic.

## 2. A ten-state automaton for all signature-preserving stems

Let b=c_current−1 be the current phase bit, and q=(j−b) mod2. The current signature L%8=4b implies (L/4)%2=b. The next low coordinate is L'=L/4+7(c+3+j−δ). Requiring L'%8=4(c−1) forces δ=q for c=1, and δ=1−q for c=2. The new parity tag is exactly b. Thus the finite control is (region,b,q); the start is (IV,0,1). A next phase chooses its unique candidate δ, then consults the high table.

The radix-four affine slope after i signature steps is 224·4^i−56. Before splitting for the next signature, the new low slope is 224·4^i−14, which is 2 mod8. Once the parity condition is satisfied, precisely one of the four residue subclasses solves the full modulo-8 condition. Hence each allowed automaton path of length i gives exactly one residue class modulo 4^i; different paths are disjoint (the two candidate phase conditions have distinct required residues). On every such cylinder all sufficiently large k realize an actual prepared direct-HM history with the listed signature steps. Indeed choose k large enough that i≤D(k); then init_ready, the exact guard table, smallGuard_iff and ready_pull construct each step. Conversely all authentic or prepared direct stems of length i for k≥1 follow this automaton.

Ten of the sixteen controls are reachable. For counting, they collapse to the following six successor-multiset classes (the merging does not claim labelled equivalence):

| Class | Controls | Successor classes |
|---|---|---|
| A | I00, III00, III01 | A,C |
| B | I01, II01 | A |
| C | III10, IV10 | B,F |
| D | III11 | A,D |
| E | IV01 (start) | C |
| F | IV11 | D |

The transition matrix has largest eigenvalue λ, the real root >1 of λ(λ−1)^2=1, approximately 1.754877666. Explicit positive right weights for A,B,C,D,E,F are 1,1/λ,λ−1,1/(λ−1),(λ−1)/λ,1/(λ(λ−1)); substitution verifies exact row sums λ times the weights. It follows directly, without invoking an eigenvalue approximation, that the path count N_i is Θ(λ^i) (compare the all-one vector to two positive multiples of the weight vector). Its initial values are 1,1,2,2,4,8,14,24,42,74,130,228,400,702,1232. The Lean module certifies the coarser all-i bound 5^i count(i,s)≤9^i weight(s), using a sixteen-state integer weight table and induction, in particular N_i≤9(9/5)^i.

This replaces the previous 2^i estimate with the exact exponential growth rate of the symbolic direct-stem cylinders. No root reachability follows from membership in a cylinder.

## 3. The logarithmic depth bound is asymptotically sharp for prepared histories

Take the three labels (2,0),(1,0),(1,1). The successive required parameter residues are k=1 mod4, k=9 mod16, k=57 mod64. The high regions are III,I,III, and the final control is III00. For k=57+64t the resulting low coordinate is

    L=224k+176−56t,     j=24k+20.

Now repeat label (1,0) r times. The high region enters I and stays there; phase1 and the even exponent stay unchanged. The low recurrence is L'=L/4+168k+168 with fixed point 224k+224. Its deficit after the initial three labels is 8(6+7t), and divides by 4 at each repeat. All r signatures are valid iff 4^r divides 6+7t. Since 7 is odd, this gives a unique t modulo 4^r. Pick that representative plus 4^r. Then k=Θ(4^r), i=3+r≤D(k), and the preceding exact table constructs a legal prepared direct inverse history of length i. This proves an Ω(log k) family and shows a fixed finite direct-depth cutoff cannot be valid, even with exact high guards.

The existing universal logarithmic bound is therefore of the correct order. This does not claim that the authentic root ever visits any such prepared history.

## 4. Improved uniform density bound for Far-to-small / Equal entries

Reuse the virtual-word congruence and leaf-slope proof in FrontierAffineSieve.md. Put α=log2 φ and γ=log2 λ. The new bound for internal depth i is O(λ^i) disjoint classes modulo 4^i. Shallow leaves through d contribute O(K(φ/2)^W+λ^d φ^W), because the sum of (λ/4)^i converges. Deeper leaves require an internal prefix of depth d, contributing O(K(λ/4)^d+λ^d). Count the O(W) small k outside the wide virtual window and handle k=0 separately.

Choose d=floor((1−α)W/(2−γ)), and W=floor(log2(K)/(1+γ(1−α)/(2−γ))). The three dominant terms then have exponent

    β = 1 − (1−α)/(1+γ(1−α)/(2−γ)) ≈ 0.74703842.

Thus the possible authentic Far-to-small and Equal entries of the whole direct frontier have at most O(K^β) parameters in any interval of K consecutive nonnegative integers, uniformly in its origin. Using only the certified rational count bound λ≤9/5 gives the slightly weaker exponent 0.75041593; the exact λ derivation is elementary paper arithmetic. The previous exponent 1/(2−α) is approximately 0.76583864 (corrected decimal).

The residual challenge is unchanged: density zero is not emptiness, and non-direct Middle producers have not been excluded. The all-parameter finite-state high guard supplies an efficient exact front end for the forthcoming proof-carrying affine virtual checker, without enormous powers.
