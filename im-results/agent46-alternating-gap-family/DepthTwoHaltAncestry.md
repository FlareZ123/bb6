# No authentic clean depth-two even boundary halts in its first phase

**Theorem (canonical interface, exact finite-language proof).** For every one of the nine literal alternating-gap machines, whenever the authentic blank orbit reaches E(m,x,y)=20 3^m 4 3^x 4 3^y 2 at an even boundary, it subsequently either reaches another even boundary or enters an infinite odd ray. It cannot query F1 before its next even boundary. This holds for arbitrary natural m,x,y, including simultaneous underfunding.

The complete [depth-two classification](DepthTwoFirstPhase.md) gives precisely 110 halting parameter cells across the nine variants. Some cells have unbounded y; all have fixed m and x. Their union is a regular language of complete words (terminal 2 is required; arbitrary trailing suffixes are **not** permitted). For each cell the target automaton is a singleton with a 3-loop just before terminal 2 if y is unbounded.

For each machine use the sound descending ancestry filter of [BoundedHaltAncestry.md](BoundedHaltAncestry.md):

    L_0 = 20 Sigma* union 3 Sigma*
    L_(i+1) = L_i intersect ({202} union Image(L_i)).

The induction is on i, not on orbit time: every authentic canonical boundary belongs to every L_i because the root is 202 and its successful successors are included by the image. Four machines use the exact closed alphabet 0..4, and five use the sound abstraction 0..4,H (H>=5) with all allowed transition images. Targets use only 0..4, so an empty abstract intersection suffices. The construction accounts for both output parities, including terminal decoder emissions.

All cell intersections become empty, at the following maximum depths:

| F0 | Cells excluded | Max filter depth | Final filter states |
|---|---:|---:|---:|
| 0RE | 8 | 59 | 2892 |
| 0RA | 8 | 59 | 3282 |
| 1RA | 8 | 59 | 2895 |
| 1LA | 8 | 57 | 2363 |
| 1LB | 8 | 59 | 2903 |
| 0RB | 8 | 58 | 2263 |
| 0LE | 8 | 59 | 2359 |
| 1LC | 24 | 61 | 2651 |
| 0LC | 30 | 58 | 2175 |

[Driver](depth-two-halt-ancestry.js) and [full receipt](depth-two-halt-ancestry-certificate.json) reproduce the individual emptiness depths. Run node depth-two-halt-ancestry.js F0. All 110 cells are excluded by depth 61; the depth is a number of language refinements, not a finite trajectory cutoff.

Together with the shallow theorem, no authentic clean boundary of depth one or two can halt in the following phase. The claim does **not** exclude a later halt after another even return, nor does it assert that all authentic even boundaries are clean or of bounded depth. The higher-depth and dirty-word classes, notably the unbounded lifted autonomous halt cylinder, remain to be resolved. No source-Lean acceptance or Canonical37 decrement is claimed.
