# F368: exact reverse cylinders for capped clean blocks

**Paper theorem and exact BigInt computation. No original-source Lean acceptance of the new inverse theorem, no blank-root verdict.** The forward recurrence and 457-state cap302 graph are the existing [valuation-block model](README.md) and [Agent45 closure](../agent45-raw0-far/F368-bounded-pending.md). The individual edge inverse and finite concrete-target decidability were already established in [degree-drift.md](degree-drift.md). The new contributions here are arbitrary-path image composition, the exact root path degree criterion, incoming-label fan-in counts, and forced hazard-chain minimum degrees.

## Exact two-sided cylinder bijection

Work over F2[z], X=1+z. A capped edge from suffix s to t is r pending returns (r≤302) followed by a clean return. Pending outputs are zero words of total length M; the clean output has length m and polynomial V (deg V<m, with V=0 allowed). Let e=M+m+1 and L=V+z^m(1+z+...+z^M). Then the whole edge is an exact bijection

    P=X^r(1+X H)   <->   Q=L+z^e H,    H any polynomial in F2[z].

Indeed v_X(P)=r, and the established forward block equation gives
X Q=z^(M+m+1)(1+XH)+z^m+X V. The identity (1+z)(1+...+z^M)=1+z^(M+1) gives the claimed Q. Conversely a polynomial Q belongs to the edge image iff Q≡L mod z^e; stripping its trailing e coefficients gives H=(Q+L)/z^e and the unique nonzero predecessor P. In particular the exact prior valuation is r, with no extra phase check. The fixed trailing bit word in high-to-low order is 1^(M+1) followed by the emitted clean word. The sentinel is not lost: L has degree e-1; when H=0, P=X^r. The exact degree drift is M+m-r, also for H=0.

## Arbitrarily long paths: exact output cylinder

For a suffix-coherent finite list of capped edges, the output image is a single residue class Q≡R mod z^E, E the sum of their e values, and every member has exactly one input for that specified list. Start with E=0,R=0. On appending edge (r,e,L), solve

    H ≡ X^(-r-1)(R+X^r) mod z^E;
    R_new = L + z^e [H]_(<E),     E_new = E+e.

X is a unit modulo z^E. This is exactly the previous image condition on the new predecessor X^r(1+XH), so induction proves necessity and sufficiency, including all intermediate phase tests and nonzero inputs. There is no upper bound on the polynomial degree. The inverse is explicit, and the forward map is injective on the specified input cylinder.

If the path contains n normalized sections (sum of r+1), its degree drift is E-n. For a nonempty path R is nonzero (its last edge's L is nonzero). R is the unique output of minimum degree, and its inverse has degree deg R-(E-n). In particular a specified path starting at AA is realized by the genuine polynomial seed 1 **iff deg R=E-n**, since over F2 the only nonzero degree-zero polynomial is 1. A larger degree is a rigorous exclusion of that entire abstract path as a blank-root itinerary, not merely a failed representative simulation. This is a dual, z-adic image test to the existing X-adic phase-cylinder test. It does not decide the union over all possible paths.

## Exact finite reverse graph and concrete-target decision

Build the incoming list indexed by destination suffix and match its trailing-coefficient labels. The existing source-accepted rank in [Agent39's dossier](../agent39-f368-batch/README.md) strictly increases on each actual normalized section, so it decreases on every inverse block. Therefore for a specified concrete nonzero polynomial Q and suffix t, reverse DFS terminates and decides whether (Q,t) lies on the genuine root's capped prefix. This decides a concrete target, not the infinite family Q≡0 mod X^303. All valid inverses are retained; the algorithm does not assume uniqueness where labels overlap.

The independently executed [inverse.cjs](inverse.cjs) constructs the exact cap graph with 457 suffixes and 138,471 edges. There are 15,347 distinct (destination, trailing label) pairs. For each destination the exact maximum number of matching incoming edges is the largest sum of multiplicities along a reversed-label trie path. Every such maximum is realizable by a nonzero polynomial (take the longest matched label).

- 74 destinations have worst-case fan-in 1; 403 have fan-in at most 15.
- AA has largest worst-case fan-in 51,481; long all-ones tails can match many edges.
- 276,942 exact BigInt edge roundtrips (two quotient choices per edge) passed, with strict rank decrease. A small authentic-prefix regression through 64 blocks / 194 sections retained every actual predecessor; max matching fan-in there was 200. This is an inverse regression, not a new long-run bound.

## Two forced incoming hazard chains

The known state-dependent hazardous pairs from [Agent45's excursion table](../agent45-raw0-far/F368-inner-excursions.md) include rows 218 and 256 at exact valuation 307. Zero-based row indices use the lexicographically sorted 457 suffixes. Their only incoming capped chains are:

- Row 218: 333 --(r=33,M=34,m=292)--> 220 --(r=1,M=2,m=16)--> 218. Composite trailing constraint E=346, R=0x26666666666666666666666666666666666666666666666666666666666666666666666666666666666667ffff. Exact minimum target degree among valuation-307 polynomials with this incoming chain is 653 (source degree 343).
- Row 256: 289 --(r=6,M=7,m=26)--> 256. E=34, R=0x3ffffffff. Exact minimum target degree at valuation 307 is 341 (source degree 314).

For the extremum, write Q=X^k J with J(1)=1. The image condition is J≡X^(-k)R mod z^E. Its canonical representative J0 has degree <E; if J0(1)=1 it already minimizes degree, otherwise J0+z^E is a minimum-degree odd-parity representative. Multiplying by X^k proves the exact extremum; the code reverses and replays each minimizing witness. These bounds concern prepared configurations with the indicated incoming chain, not a bound on the genuine root. Forced chains apply only before a first cap violation; paths with earlier >302 runs are not excluded.

Known hazard rows' fan-ins (ignoring the valuation restriction):

| row | incoming edges | distinct labels | max matching edges |
|---:|---:|---:|---:|
|41|72|58|72|
|75|11|9|11|
|83|4|3|4|
|142|5|5|5|
|209|15|12|15|
|217|5|4|5|
|218|1|1|1|
|256|1|1|1|
|260|11|9|11|
|274|11|9|11|
|298|4|3|4|
|343|11|9|11|
|390|11|9|11|

## Remaining root obligation

The infinite target family at the first cap violation still needs an all-time exclusion or actual root hit. The exact reverse cylinders are a useful interface for target-specific backward proofs, and demonstrate that inverse state-only pruning can be strong for certain non-AA hazards but weak at AA. They do not by themselves establish a finite symbolic backward closure. Fixed local congruence invariants remain ruled out by the prior [mixed-modulus obstruction](../agent39-f368-batch/MixedModulusBarrier.md).

The local shell returned ClientError and Python session creation returned TooManyActiveSessionsError; the BigInt implementation was executed in the connector JavaScript runtime. Mathematics is a paper proof from the existing recurrence and rank, with finite graph outputs checked computationally, not new source-accepted Lean declarations. No workflow was created.
