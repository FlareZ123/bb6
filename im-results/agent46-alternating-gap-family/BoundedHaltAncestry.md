# All-time exclusion of the bounded autonomous three-counter halt region

**Theorem (paper-level canonical-map proof with finite-language certificates).** For every one of the nine literal alternating-gap machines, no authentic blank-start even boundary has a prefix

    20 3^m 4 3^x 4 3^y 4 W

in the autonomous F1 region of [ThreeCounterClassification.md](ThreeCounterClassification.md) with m<=89. This is every bounded-outer-counter row of that exact 24-row table, including all its unbounded third-counter rays; the sole table family extending beyond this bound, m>=90,x=12,y=2, remains open. The result is not a finite trajectory run: it excludes the entire indicated region at arbitrarily late even boundaries, including arbitrary finite natural gap suffix W. It is not a proof of global nonhalting or of a weighted Cover.

## Inductive ancestry filter

Use the exact canonical return S, with successful outputs starting either 3 (odd) or 20 (even). The root is C(202). Let L_0 be the regular language 3 Sigma* union 20 Sigma*. Define

    L_(d+1) = L_d intersection ({202} union Image_S(L_d)).

Every authentic canonical word is in L_0. If every authentic canonical word is in L_d, then the root belongs to the explicit singleton and each other authentic word is a successful output of an authentic word in L_d. Thus every authentic word belongs to L_(d+1). This is an induction on d over the **entire** authentic orbit, not an induction over a bounded trajectory. Intersection also makes the filters descending. An empty intersection L_d with a forbidden language proves all-time exclusion.

For 0RA,1RA,0RE,1LA use alphabet 0..4, which is exactly closed: the canonical scanner/decoder emits no new gap above 4 on this input alphabet and modifies a copied gap only by nonpositive shifts. The finite transducer builder checks every reachable output edge and end emission for closure. For 0RB,1LB,0LE,1LC,0LC use 0..4,H (H denotes all gaps >=5), with the sound abstract transducer from [InverseEven.md](InverseEven.md). Each H input has the union of concrete actions on 5..13, with emitted gaps >=5 clamped to H. This represents every concrete successful return, so its possibly spurious extra images preserve the induction. No strict t=3 gate assumption is made.

Compute Image by the product of the input DFA and the two parity branches of the streamed transducer. Emit each output label into an epsilon-NFA, append the exact terminal emissions only on accepting input states, and determinize the resulting language. Delete NFA nodes with no accepting continuation before subset construction. DFA minimization uses exact partition refinement. Only successful returns are included; halted input words have no image, and the proof does not assume that the root never halts. The checker throws on a state cap, rather than claiming an exclusion.

## Exhaustive target partition and outcomes

The autonomous classification has no halt with x>=18. Its y-dependent formulas are constant on the ray y>=5. Enumerate m=0,...,89, x=0,...,17 and y=0,1,2,3,4,5, where y=5 denotes every y>=5. Keep exactly the true cases of the existing expectedHalt formula. This partitions the bounded bad region into 123 disjoint prefix languages, each with arbitrary suffix W. The last case uses a 3-loop for the third counter. Product reachability tests disjointness of each language from the descending ancestry filters.

| F0 | Alphabet | Depth by which all 123 cells excluded | Final DFA states |
|---|---|---:|---:|
| 0RE | exact | 130 | 20497 |
| 0RA | exact | 135 | 23818 |
| 1RA | exact | 130 | 21347 |
| 1LA | exact | 130 | 19472 |
| 0RB | abstract | 135 | 19742 |
| 1LB | abstract | 130 | 20041 |
| 0LE | abstract | 130 | 18154 |
| 1LC | abstract | 130 | 18336 |
| 0LC | abstract | 130 | 18130 |

Thus all 1,107 variant/cell checks succeed. The depth is an ancestry-language iteration depth, not a time bound on when a machine may halt. The [bounded-halt-range.js](bounded-halt-range.js) driver regenerates the targets from the existing autonomous classification and the [inverse-exact-range.js](inverse-exact-range.js) image engine. Run node bounded-halt-range.js VARIANT 135. Each bounded-VARIANT-range-certificate.json records the exclusion depth per cell. The 0RE receipt was produced by the same recurrence before consolidation of the driver, with additional execution timings. No claim is made that the finite language engine itself has been kernel-checked.

## Remaining root obligation

The table's unbounded lift m>=90,x=12,y=2 is not covered; neither are F0-dependent halts, other longer-prefix halts, or configurations with dirty separators. A direct attempt to forbid the factor 4 3^12 4 3^2 4 at every position is not inductive even on the 135-step ancestry overapproximation for 0RE: a newly creating input exists, with long leading 3-run and tail 200 3^12 200144. This is an abstract counterexample to that proposed invariant, not an authentic reachable state. The missing argument must use the previous-even boundary or the active-stack budget rather than unconditioned factor avoidance. The already proved bounded common (12,2) exclusion is subsumed as a table region by these checks, but its stronger statement for arbitrary suffix after two separators remains separately documented in InverseEven.md.
