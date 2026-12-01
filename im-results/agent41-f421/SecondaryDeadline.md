# F421 secondary deadline index

The previous mixed-four guard requires each tracked exceptional row to remain protected for the whole horizon. Here an arbitrary finite prefix may undergo legal deletions, provided its outgoing threshold stays divisible by four. This is a more flexible certificate for the untracked remainder of the secondary P list.

## Exact normalized scan

The source projection in F421SecondaryFlexible.lean uses a clock h and decremented lengths p-1. Set H=2(h+1), initially 2. For p>=3, a safe scan has precisely these transitions:

* p<=H: delete iff p is even; replace H by H+p.
* p>H: survive iff p-H>=3; output p-H and replace H by 2H.

After a safe scan, append the birth 2*2^m+H_end, where m is the **old** list length. The equivalence follows by substituting H=2(h+1) into pOnlyDrain, pOnlyDrainSafe and pOnlyFlexStep. For an even terminal p, the new h is h+p/2, giving H+p. For a survivor it is 2h+1, giving 2H.

## Weighted prefix-deadline theorem

Rows are ordered by birth, and a row's incoming thresholds depend exclusively on earlier rows. Fix its birth time b and initial P. If H_t denotes that incoming threshold at cycle t, while the row survives its length immediately before cycle t is P minus the sum of H_s for b<s<t. Consequently it survives every cycle through t iff sum_{b<s<=t} H_s +3 <= P. Its first critical cycle is the smallest t with sum H_s >= P-2. At this cycle let p=P-sum_{b<s<t}H_s. Then p>=3 and either p<=H_t (terminal; even p deletes legally, odd p fails) or p-H_t is 1 or 2 (short-survivor failure).

Insert the row into the time profile for subsequent rows: double H on its surviving cycles, add p to H at its legal death, leave H unchanged thereafter. Keep the old-list row count on all cycles in which the row is alive before scanning. This count and the final H at a birth cycle determine the next appended row. The profile is piecewise constant: an insertion introduces at most birth, death and post-death breakpoints. A randomized interval treap with exact integer endpoints, subtree weighted sums, lazy doubling and count increments, and residue masks supports deadline search by prefix sum. A fixed prefix of m rows requires expected O(m log m) arithmetic operations and O(m) intervals, independent of the time horizon as an iteration count (not independent of integer bit length). A full birth-generating run still enumerates births and is not an astronomical solver.

When a prefix failure occurs, reduce the safe cap to the preceding cycle. Continue scanning later rows only through that cap, so any earlier failure is discovered; at an equal cycle, the earlier row already fails first. Prefix independence makes the result exact for the tracked rows.

## Divisibility boundary certificate

Suppose the tracked prefix can be scanned safely at every cycle through K and its outgoing H is divisible by 4 at each such cycle. Suppose also that all initial suffix lengths are positive multiples of 4 and the whole starting list is nonempty. The whole suffix and all future births are safe through K without evaluating them.

Proof: at each scan, a multiple-of-four p either deletes with H+p still divisible by four or survives with p-H a positive multiple of four, hence at least four, and outgoing 2H divisible by four. The birth 2*2^m+H_end is also divisible by four and at least four since m>=1. Induction over rows and cycles proves the claim. Prefix-only evolution has no births, since all births are appended after it. In contrast to mixedFour, exceptional prefix rows need not be protected for the full horizon and may delete. If the prefix certificate fails at q but succeeds until q-1, the suffix conditions certify q as the exact earliest failure of the full scalar guard. A scalar guard failure alone is not a Turing-machine halt.

## Reproduction and status

Run `node secondary_deadline_index.js` or import `selfTest()` (see script's exports). The deterministic comparisons returned 1800 full runs, 1800 prefix runs, 1264 suffix certificates, 802 failures, 998 safe runs and 782429 visits. A synthetic 8215-bit horizon with a constructed guard failure took 21 visits; a synthetic safe certificate took 6. These are not computations of the authentic next-secondary input.

F421SecondaryDeadline.lean contains the scalar deadline theorem, the prefix/suffix induction, and a bridge to the existing source safety predicate. Its compilation is pending; the JS is tested but is not a kernel-checked certificate generator. The authentic next-secondary P list still has unknown recent ancestry/deletion history, and no proof establishes the required four-divisible untracked suffix. No new unconditional Cover, F421 decision, global BB(6) upper bound, or exact BB(6) value is claimed.
