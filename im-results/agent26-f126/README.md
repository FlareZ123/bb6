# F126: exact two-pass section reduction

**Machine** `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA`, historical family F126, zero-based representative 174 of `resources/11-29-2026-BB6_holdouts_515.txt`. No whole-machine classification is claimed.

## Source results

- `F126GapDrain.lean` (d1aca7f, [source audit 46301862326](https://github.com/FlareZ123/bb6/actions/runs/46301862326)): arbitrary-tail parity rules for four preceding zeros; even unary length y adds six ones at cost 5y+8, odd y replaces it with 1^6 0^(y-2) 1^3 at cost 5y+10.
- `F126SweepTransducer.lean` (aeb237d, [accepted audit 46304124022](https://github.com/FlareZ123/bb6/actions/runs/46304124022)): 22 exact lemmas, including both left frames, short gaps, four-zero and implicit blank turns, arbitrary unary right sweeps, and B conversion.
- `F126RightPass.lean`, `F126LeftPass.lean`, `F126Section.lean` (f2db8f4, 9b7b4c7, 8429d91): arbitrary-length pass relations and section-invariant criterion. Local typechecking used a temporary interface stub for coverage dependencies; the real transitive [source audit 46304637410](https://github.com/FlareZ123/bb6/actions/runs/46304637410) succeeded. The full section criterion is now accepted.

## Arithmetic description

Use nearest-head-first run lengths [y,g,x,...] (ones, zero gap, ones, ...); rightBlank is A on the first blank beyond the rightmost one. At raw clock 40 the root is [3,2,6]. For y even >=4 start frame A with buffer [y-1]; odd y>=3 start F with buffer [y]. The left frame stores a buffer of unary runs separated by singleton zeros.

For a finite short gap g and next ones length x, the following cases cross the gap and all x ones. Write x=need+2k+odd, where odd is 0 or 1. Prepend base+2k to the buffer, with an extra run 2 immediately after it only in the indicated cases. Next frame is F when odd=0, otherwise A.

| frame,g | need | base | extra | clock before parity sweep |
|---|---:|---:|---:|---:|
| A,1 | 3 | 4 | none | 8 |
| A,2 | 4 | 3 | 2 | 10 |
| A,3 | 2 | 2 | 2 | 7 |
| F,2 | 4 | 5 | none | 8 |
| F,3 | 2 | 4 | none | 5 |

Add 8k+odd steps for the remainder. The scan stops at A or F with at least four zeros, at implicit blank, or F with a one-zero gap. A turn consumes four zeros, writes six ones at the left base, increments the first buffer count by one, begins A-right. F four-zero turn consumes four zeros, writes five ones at the left base, begins B-right. F one-zero turn consumes the first one of the next left block, leaves three ones then gap1 then its remaining x-1 ones, begins A-right. Handle implicit left blank directly. All local atoms permit arbitrary untouched tape tails.

Right phase processes buffer nearest first. A preserves the next n ones; B consumes n>=2, adds one to the prior left base, and prepends three ones with a zero gap of length n-2 (merge if zero). Alternate A/B; the terminal blank is handled exactly. See `section_exact.py` for the clock and normalization formulas.

## Additional accelerated rules

- `F126EvenBatch.lean` (f708ff2, [audit 46305017495](https://github.com/FlareZ123/bb6/actions/runs/46305017495)): q four-zero drains at even y=4+2k produce y+6q and consume 4q zeros, with exact clock q(10k+28)+15q(q−1). Source audit succeeded.
- `F126OddReset.lean` (3cb24f3): for any untouched tail, top 1^3 followed by eight zeros becomes 1^20 in 151 raw steps. Local literal reduction passed; [source audit 46305109077](https://github.com/FlareZ123/bb6/actions/runs/46305109077) dispatched.

## Reproduction and remaining obstacle

Run `python im-results/agent26-f126/section_exact.py --sections 10000 --check 1000` (Python 3.11+). 1,000 independent literal zipper checks matched both raw clock and tape. The 10,000 batched sections from root gave:

- clock 588 decimal digits, prefix 15099251136886270126;
- SHA-256 of decimal clock: 2bb52ef8a0170eb1fead6d6e39d537d45576e25abfe6383ec99e9640c0942acb;
- SHA-256 of compact JSON [clock,run-word]: 67f748ab9567469ff814e8de889458376e65c1ff7355d790d84f6e4b126ca1e8;
- maximum and final run count 645.

This is finite computational evidence, not a nonhalting proof. The simulator returns None for insufficient short runs, not necessarily a halting decision. For a whole-machine result prove `Section` closure of an invariant containing root, then apply `never_of_section_invariant`.

Do not restart naive simulation or assume every interior block stays even. At 438171 in a separate 1M-macro run an odd interior length 19 appeared; later length 11 appeared. The F1 turn shortens an interior run by one; repeated short-gap interaction is the mathematical obstruction. Broad arbitrary-even-tail invariants are not closed at every section. Bounded run-length residue abstractions with two-stack ngram refill and section-level k-gram saturation did not close (small unsafe artificial branches or resource limit). A better direction is regular-language post-image for the entire run-word transduction with phase-sensitive automaton state merging, or a structural invariant tracking the F1-turn debt. Streaming transduction is possible: process the left scan buffer in reverse buffer order, guess parity of its first right-sweep phase, alternate phases and verify the guess at the turn; output counts via affine shifts, merging adjacent ones across zero gaps. This avoids two-stack abstraction losing prefix correlation.
