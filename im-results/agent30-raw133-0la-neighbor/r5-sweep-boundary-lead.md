# r5 sweep-boundary lead (not a Cover)

The exact table is `1RB0LF1RC---0RD1LD1LE0RE0LA0RA1LE1LF`. Use the proved return rules in [F17R5Macro.lean](F17R5Macro.lean), rather than nearest-bit saturation. In its zipper convention the left list begins at the scanned cell, right list begins immediately to its right, and both are nearest-first.

At the first A configuration at each successive record-low head position, empirical blank-start records have the head at -3j and scan 0. The left tape is blank and the right tape begins with a growing chain of 001 blocks (after accounting for the scanned 0). Encode each 1 on the right by its preceding zero-gap length, counting the scanned zero in the first gap. Examples below are finite observations from primitive simulation, not inductive claims.

| j | primitive clock | gap word |
|---:|---:|---|
| 1 | 9 | 202 |
| 2 | 20 | 223 |
| 3 | 87 | 22022202 |
| 4 | 106 | 22232202 |
| 5 | 193 | 22220220223 |
| 6 | 228 | 22222320223 |
| 7 | 389 | 222220223232202 |
| 8 | 432 | 222222323232202 |
| 9 | 509 | 222222202220232202 |
| 10 | 568 | 222222223220232202 |
| 11 | 749 | 222222222022022320223 |
| 12 | 824 | 222222222232022320223 |

A potentially useful split is the paired record-low orbit: one phase has a 0 gap following the long leading chain of 2s, the other has a 3. The second boundary after the first preserves most of the suffix and grows the leading chain. This is a more structured induction target than unrestricted return-to-A configurations.

The exact `a0_010` identity already supports scanning an arbitrary leading chain: A with left `0::L` and right `010 ++ R` becomes A with left `0001 ++ L` and right `R` in 5 primitive steps. Repeating yields an exact zipper transfer of a right prefix `(010)^k` into a left prefix `0(001)^k` followed by L, for any k. (For k=1, `0(001)=0001`; induction substitutes `001 ++ L`.) This follows directly by induction from the checked identity; the new arbitrary-k transfer is not separately Lean-checked here. Exploit that chain in a record-boundary recurrence; the nontrivial part is how the remaining gap-word suffix is rewritten in the intervening right/left sweeps. Do not infer safety simply from the observed gap alphabet {0,2,3}.

Reproduce the sample with a sparse set of 1 positions, starting state A and head 0; record whenever state A scans 0 and the head is below every previously recorded such position. Sort 1 positions, subtract successive positions minus one, and subtract head position from the first 1 position. A missing transition must terminate the simulation, not be given an arbitrary fill.
