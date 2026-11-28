# Exact interval certificate for the first F421 secondary epoch

The normalized tag recurrence can be evaluated without repeatedly expanding the growing head. In physical coordinates a live row at rank i loses exactly 8·2^i per cycle, using its **pre-cycle** rank. A new row has P length 16·2^m where m is the pre-cycle head count, and increments cumulative Q birth credit by that length minus one. Q credit differences, less positional offsets, recover the Q runs. See the exact commuting proof in [F421PhysicalLedger.lean](F421PhysicalLedger.lean), which works for all positive base budgets.

Number rows chronologically, retaining the original far-to-near ordering of the eight initial rows. A certificate supplies only their exclusive stop times, with H+1 marking survival at horizon H. For row j, its cost through time T is the sum of 8·2^(number of older live rows at t) over its active cycles t<T. A death must exactly exhaust its birth P length; a surviving row must have strictly positive remainder. These tests guarantee the precise death cycle because each active-cycle cost is strictly positive. Birth masses and credits are independently recovered from the older intervals; the generator's proposed deaths are not trusted.

[F421IntervalCertificate.lean](F421IntervalCertificate.lean) proves the full replay theorem. [F421IntervalTree.lean](F421IntervalTree.lean) implements a lazy dyadic range-doubling / range-sum tree and proves both query and update correctness. [F421IntervalFast.lean](F421IntervalFast.lean) proves that a successful complete executable check returns exactly the physical tag iterate. All four modules were locally kernel-compiled with Lean 4.36.0-rc2; the final `check_sound` theorem depends only on propext, Classical.choice and Quot.sound. This is a proof about the normalized recurrence; original-source transport through F421CreditSource is still needed.

The independent Python certificate generator/checker [interval_certificate.py](interval_certificate.py) reproduces all 32,750 cycles in approximately three seconds, checking all 32,758 rows (24,543 deaths, 8,215 survivors). It independently evaluates interval expenditure and reconstructs the complete P/Q endpoint. The largest capped active list has 306 entries. The far-to-near head-only endpoint SHA-256 is 7ae95dbb5b2edef77a032990b0c846cf0640adf9e796dacd02669cf78b38884a, using decimal P, space, decimal Q and newline for each pair. The first eight head pairs agree with BoundaryEpoch's independently computed checkpoint. Small horizons 0, 1, 2, 3, 10, 100, 500, 1000 also agree with direct normalized replay. Lean's executable checker returns `some 8215` for the same generated stop list; this numerical statement is not yet a kernel-accepted closed theorem. A full unchunked kernel reduction is being tested.

Reproduce from this directory:

    python interval_certificate.py --events events.txt --dump head-pq.txt
    export LEAN_PATH=.
    lean -o F421PhysicalLedger.olean F421PhysicalLedger.lean
    lean -o F421IntervalCertificate.olean F421IntervalCertificate.lean
    lean -o F421IntervalTree.olean F421IntervalTree.lean
    lean -o F421IntervalFast.olean F421IntervalFast.lean

No machine classification is claimed. Next, transport the interval checker through the actual source tag theorem; use a bounded-memory, chunked numerical certificate, then check the compressed crossing to the authentic tertiary seed rather than repeating the full primary epoch.
