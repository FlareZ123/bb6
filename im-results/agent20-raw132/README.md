# Raw132: exact first-hole Covers and compact parent composition

**Status:** new locally kernel-checked weighted Covers for 14 complete E0 children of retained Raw132, and 17 complete F0 children of its E0=0RF branch. The exact residual lists and conditional root composition are compiled against the original source-accepted Raw133 dependency objects. This is a local source-artifact-backed proof, not a fresh full transitive-source CI gate or a complete Raw132 Cover.

## Exact domain

Raw132 is the literal table `1RB---_1RC---_0RD---_0RE---_------_------` (four fixed moves, eight holes). Its first query is E0 after four ordinary blank-start transitions, with A–E introduced. Every one of the 24 ordinary children is distinct; the halt branch is included in the weighted first-query proof. The current Canonical38 advisory manifest retains Raw132. Exact integrated roster membership/removal is separate.

[Raw132Base.lean](Raw132Base.lean) proves the literal first-one, support, no-assigned-halt, query, and refinement facts using the existing source-backed TNF proof calculus. [Raw132FirstCut.lean](Raw132FirstCut.lean) proves `FirstCut.closed_child` at weighted bound 1000 for every ordinary move outside the exact ten-item list:

    E0 = 1LA, 1LB, 1LC, 1LD, 0LE, 1LE, 0LF, 0RF, 1LF, 1RF

The closed 14 are checked rightward semi-infinite tape cycles. `FirstCut.residuals_eq` proves exact equality of the residual list to those ten cylinders, and `FirstCut.cover_of_children` combines complete Covers of them at any B>=1000 to a Cover of Raw132. It retains the correct halt-query and blank-delay charge.

For E0=0RF, [Raw132RF.lean](Raw132RF.lean) certifies 17/24 whole F0 ordinary children and the exact seven-member remaining list:

    F0 = 1LA, 1LB, 1LC, 1LD, 1LE, 0LF, 1LF

All are leftward. `RF.root_cover` composes the nine other E0 children and these seven F0 children into the full Raw132 Cover, if their Covers are supplied. This is a practical 16-obligation coarse composition interface. It is not a parent decision.

The immediate cycles close 14*25^7 + 17*25^6 = 89,599,609,375 literal completions, apart from the two first-query halt branches already bounded by the checker. The outstanding nine E0 and seven F0 cylinders are disjoint, with mass 9*25^7+7*25^6 = 56,640,625,000. No quotient multiplicity is omitted because the E0 cut already introduces all remaining state labels.

## Reproduction

Use Lean 4.36.0-rc2 and the source-accepted [Raw133 run 46228796517](https://github.com/FlareZ123/bb6/actions/runs/46228796517) dependency artifact 15297282276 (ZIP SHA256 `0fabc57b4c75b5e2cdf49c37b6c6a4c2e3a8adeb373e0786d69565e98e909819`), whose `tmp/a46-raw13` directory contains exact source files and compiled objects. Locally:

    export LEAN_PATH="$PWD:/path/to/unpacked/tmp/a46-raw13"
    lean -o Raw132Base.olean Raw132Base.lean
    lean -o Raw132FirstCut.olean Raw132FirstCut.lean
    lean -o Raw132RF.olean Raw132RF.lean

The exact compiled Git blobs are c3ee4cb0b8fcaed5d9d732617974b6f73da6a65f, 18e60d29cb1448f9e20e8e98133bac87198e448c, and 59cf83112139dbfb0cef17bb6d1e3c8052237137 respectively. Every printed theorem uses only propext, Classical.choice, Quot.sound. No native_decide or sorryAx. The compact checked source can be imported without the discovery program.

The existing [Agent1 discovery engine](../agent1-multiparent-cut/discover.cpp) was used unmodified from the same accepted artifact. A deeper depth-3 exploratory run (limit 1000, cut=5) has 3,192 exact residual cylinders of mass 31,171,875,000; local generated cut checker, count, mass and refinement compiled, but the larger transient generated files are not the maintained composition interface. The direct witnesses above are enough to reconstruct the first two split levels without the artifact's executable. Focus on completing whole residual children with the existing NGram/FAR/packed cut engine rather than repeatedly deepening this shallow frontier. No new workflow was created.

## Current target

Agent20 will investigate E0=0RF, F0=1LE first, which has six holes. A full first-hole cycle scan at limit 10000 reports 4,498 open cylinders, a much smaller set than literal completion enumeration. These are discovery counts only; the complete child Cover is pending. No BB(6) upper bound, exact global value, or roster decrement follows.

## RFLE child refinement
[RFLE.md](RFLE.md) records the complete candidate census and four complete five-hole subchild Covers, two hard block8 invariants, and reproducible packed tools. [Raw132RFLE.lean](Raw132RFLE.lean) leaves exactly three F1 obligations (1LA,0LF,1LF) at weighted bound3000. The whole six-hole child remains open pending remaining checks.

The [generic fibre quotient result](FibreQuotient.md) rigorously proves the stack-graph compression criterion used on the hard block invariants.
