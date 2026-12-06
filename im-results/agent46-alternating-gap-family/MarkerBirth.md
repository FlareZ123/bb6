# Exact regular birth relation for the internal 203 marker

The [last-write barrier](SeparatedFactorAll.md) permits a stronger decomposition than a raw preimage or finite ancestry filter.

Let P = 203 V, with V a nonempty natural-gap word. A fresh occurrence of P in a successful canonical output means its first 2 is **not** from the unchanged copy suffix and is not the distinguished initial even marker. A copied occurrence is not fresh (it has a literal occurrence in the predecessor).

**Theorem (all nine variants, arbitrary natural gaps).** There exist three fixed regular languages L1,L2,L3 of consumed input prefixes, depending only on the variant and not on V, such that G has a successful return containing a fresh P iff

    G ∈ L1 · P[1:] · Sigma*  union
        L2 · P[2:] · Sigma*  union
        L3 · P[3:] · Sigma*.

Here indexing is zero-based, so the first suffix begins 03V, the second 3V, and the third V. The languages are exact on the alphabet 0..11,H>=12; the appended suffix is matched literally, not by high-gap clamping.

**Proof.** By the last-write barrier, after the 203 occurrence every emitted gap is copied. If its first 2 is new, the absorbing copy boundary lies immediately after the first, second or third gap of the occurrence. Let the cut be j. The scanned input prefix consumed up to entry into the copy state emits a word ending with the first j gaps of P. Its remainder is copied literally, so the following input begins with P[j:]. Conversely any accepting such prefix followed by that suffix yields the occurrence: after entry to copy all remaining gaps are emitted unchanged and EOF accepts. The two initial parity guesses are included, but the optional distinguished even marker is excluded from the prefix-output monitor. The exact accepted transduction is unique.

Construct L_j using the existing canonical transducers: track the last three emitted gap classes 0,1,2,3,>=4 until the first entry to copy. Accept iff the remembered suffix is the initial j gaps of 203, then make subsequent prefix input reject. Nondeterminism is determinized, and the three acceptance predicates are separately minimized. For input g>=12, the exact high-gap action emits its affine shifted high gap (offset >= -7), hence its class remains >=4, and the branch and destination are independent of g. This is the established high-gap transport law; no sampling assumption. Thus the finite graph covers all natural inputs.

## Sharp final-gap constraints

For eight variants every L3 prefix ends in input gap 4; 1LC additionally permits 8 (e.g. input 18 followed by arbitrary nonempty V). The exact authentic 1LC alphabet 0..5 excludes 8, so **all nine authentic-root instances of L3 must end in gap 4**. Hence a fresh 203 whose three symbols are all noncopy, followed by any V, must consume a source prefix ending at 4 in any authentic execution and inherit V unchanged. The entire source prefix language remains relevant; the following table is only its necessary last-symbol projection on arbitrary natural inputs.

| F0 | L1 final gap | L2 final gap | L3 final gap |
|---|---|---|---|
| 0RA | 2, 3, 5, 6 | 3, 4 | 4 |
| 1RA | 3, 5, 6 | 3, 4 | 4 |
| 0RE | 3, 5, 6 | 3, 4 | 4 |
| 1LB | 3, 5, 6 | 3, 4 | 4 |
| 0RB | 1, 3, 5, 6 | 3, 4 | 4 |
| 1LA | 3, 4, 5, 6 | 2, 3, 4 | 4 |
| 1LC | 3, 4, 5, 6, 7 | 2, 3, 4 | 4, 8 |
| 0LC | 1, 3, 5, 6, 7 | 3, 4, 5 | 4 |
| 0LE | 3, 5, 6, 9 | 1, 3, 4, 7 | 4 |

Intersect these languages with the exact finite root alphabet where available. In particular for 0RE, a fresh occurrence of the dirty prepared halting prefix B = 20 3^19 20 3^4 4 3 requires a predecessor containing one of the following contiguous factors ending at the identical following suffix:

    30 3^19 20 3^4 4 3
    3^20 20 3^4 4 3
    4 3^19 20 3^4 4 3
    4 3^18 20 3^4 4 3

(the extra high-gap cases in the all-natural L1 projection are removed by 0RE's exact root alphabet 0..4). In each case the consumed prefix must additionally lie in the corresponding L_j; the projections alone are not sufficient conditions. By the existing all-time exclusion of B at the initial even marker, a first authentic occurrence anywhere must arise through one of these three exact languages. This reduction applies even when the number of earlier wrappers is unbounded, and does not assume funding.

## Computation

Run `node marker-birth.js`. The output gives raw and minimized DFA counts, exact possible final gaps, and 18,000 direct annotated-transducer comparisons of the resulting factor-birth predicate, including deliberately attached candidate suffixes. The product construction proves the result; these comparisons are diagnostics. The per-branch range probe at depths 0,12,24,36 in 0RE,0LC,1LC,0LE retained every seam type on B; no authentic reachability verdict follows. This is a new exact source-seam reduction, not a closed root invariant or a frontier decrement.
