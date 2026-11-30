# C1=0RC residual: quadratic sweep proves all-time nonhalting

**Status:** new mathematical proof for the exact one-hole table, not yet a kernel-certified Cover. It resolves the sole previously unresolved C1-code-9 leaf in the E1=1RB dossier. No whole C1 child or global Canonical decrement is claimed.

Literal table in A0,A1,...,F0,F1 order:

`[7,6,11,17,14,9,20,16,24,7,22,2]`

The ordinary rules, using state letters and standard write/move/next notation, are

| State | 0 | 1 |
|---|---|---|
| A | 1RB | 1LB |
| B | 1RC | 0RE |
| C | 1LD | 0RC |
| D | 0LF | 0LE |
| E | undefined | 1RB |
| F | 1LF | 1LA |

The sole undefined transition is E0. We show it is never read. Superscripts on tape symbols mean repetition, and all unshown cells are blank. Coordinates below are relative to the current checkpoint, not absolute tape coordinates.

## Exact recurrence

Let S(n), n >= 1, be A scanning a blank at coordinate 0, with all negative coordinates blank and right tape

    1^(2n) 0 1^(n+1)

starting at coordinate 1. The blank root reaches S(1) in 18 primitive steps (head at -2 in initial coordinates, left run at -1,0, delimiter at 1 and right run at 2,3). This exact finite prefix follows from the literal rules; the companion script checks it.

Claim: S(n) reaches S(n+1), translated two cells to the left, in exactly

    T(n) = 3n^2 + 15n + 14

ordinary transitions without reading E0.

### Sweep lemma

Suppose C scans the first of m >= 1 consecutive ones, with a one immediately to its left and a zero followed by an arbitrary suffix immediately to the right of the run. The preceding one is the stopping sentinel. C1 writes zeros and moves right m times. C0 writes one and moves left to D; D0 writes zero and moves left to F. F0 writes one and moves left m-1 times, until the sentinel. F1 preserves it and moves left to A. Therefore the old run of m ones becomes m-1 ones followed by one zero; the old delimiter becomes a one, the suffix is unchanged, and A scans immediately to the left of the sentinel. The cost is m+2+(m-1)+1 = 2m+2. All steps are defined, including m=1.

### Setup

At S(n), A0 writes one and moves right to B. Each pair B1/E1 converts two ones into 01 and moves two cells right, returning to B. Thus n pairs leave 1(01)^n in coordinates 0 through 2n, and B scans the zero at coordinate 2n+1. B0 writes one, moves right to C scanning the right run of n+1 ones. Apply the sweep lemma with m=n+1 and sentinel at 2n+1.

At cost 1+2n+1+2(n+1)+2 = 4n+6 the head is A at coordinate 2n, on a one. The tape has the form

    (10)^n [A:1] 1^(n+1) 0 1

from coordinate 0. The A-scanned initial run has length n+2 (including the scanned one).

### Moving the delimiter left

More generally, suppose A scans the first one of a run of L >= 1 ones, followed by a zero and a run of R ones, with a zero directly to the left of A. A1 preserves the scanned one and moves left into B. B0 writes one and moves right to C, which now scans the initial run of L ones; its new sentinel is the one B just wrote. Apply the sweep lemma with m=L. A lands two cells to the left of its old position. The cost is 2L+4. The old delimiter is now one and joins the right run; the new delimiter is one cell left of the old one. There are L consecutive ones to the right of the new A head. If that head scans a one, the run including the head has length L+1; if it scans a blank, the run to its right has length L.

From the setup configuration, n successive sweeps have A landing on the preceding one of the remaining (10) prefix, so after j such sweeps, 0 <= j <= n, A is at coordinate 2(n-j), the preceding prefix is (10)^(n-j), its scanned run length is L=n+2+j and the right run has length R=1+j. This is a direct induction on j.

At j=n, A is at coordinate 0, with L=2n+2 and R=n+1. Its left two cells are blank. One final sweep writes the first of those blanks, lands in A on the second blank at coordinate -2, leaves L=2n+2 ones to its right, and increments the right run to n+2. All cells further left remain blank. This is exactly S(n+1).

The total cost is

    (4n+6) + sum_{j=0}^n [2(n+2+j)+4]
      = (4n+6) + (n+1)(3n+8)
      = 3n^2+15n+14.

Only E1 is executed in the setup pair loop; E is never entered in either sweep lemma or the moving-delimiter sweeps. Hence E0 is never read along the entire finite positive-time segment.

## Conclusion

Induct from the exact 18-step blank-root prefix. There are arbitrarily many ordinary steps in the chain S(1), S(2), ... without ever reading E0. The head positions of these checkpoints are -2n in the original coordinates. Every completion of the missing E0 transition therefore has the same infinite authentic blank-start orbit, independently of the completion (including an immediate halt instruction there). This proves all-time nonhalting of the one-hole cylinder. It is not an empirical extrapolation.

The separate finite regression script checks the 18-step prefix and the macro for n=1..128. The proof is the parameterized sweep argument, not the finite regression. A source-level formalization and weighted Cover graft into the C1-code-9 replay tree are the remaining integration steps.
