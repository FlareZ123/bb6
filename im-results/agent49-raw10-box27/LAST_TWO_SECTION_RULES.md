# Section rules for the last two 12/19 cylinders

Use extract_section_rules.py to discover exact finite arbitrary-tail rewrites, rather than trying to fit the long complete-return recurrence to a polynomial. Sentinel -1 means an untouched list suffix; no literal transition reads it. The sample covers 66 distinct rewrites / 2425 returns of the first row, 28 distinct / 2652 returns of the second in 30000 steps. These are diagnostic rules pending a complete invariant.

For the second row (B section), every observed left stack is 10 followed by a word of frames 11110 or 111111110 (no counterexample in 100000 microsteps). The following prefix transformations preserve arbitrary L/R (unless exact end shown).

| Left prefix | Right prefix | steps | new left | new right |
|---|---|---:|---|---|
| 10 L | 00 R | 6 | 10 L | 01 R |
| 10 L | 01101 R | 7 | 1011110 L | R |
| 10 L | 011001 R | 9 | 1011110 L | 0 R |
| 10 L | 010101101 R | 11 | 10111111110 L | R |
| 10 L | 0101011001 R | 13 | 10111111110 L | 0 R |
| 10 L | empty | 6 | 10 L | 01 |
| 10 | 01 | 13 | 10 | 00101 |
| 10 L | 010101 (exact) | 18 | 10 L | 00100101 |
| 1011110 L | 010100 R | 19 | 10 L | 00100100101 R |

The longer left-return rules pop frame words and expand them into repeated 001 triples. Need prove generalized sweep of arbitrary frame word (induct on list of frames, with F4/F8 distinct atoms), then construct a section grammar for right prefixes and cases of empty/nonempty frame word. Do not claim that all independent combinations of frames and observed right words are reachable or safe. The first row uses the analogous A-section prefix 11 with intermediate left blocks of 0111111. Its long left-return rules can be reduced to a variable sweep, while right-side section rules push frames. Exact known finite atom outputs may be emitted as rfl proof terms. This substantially shrinks the remaining analytic problem to symbolic word-language closure; no unconditional result for either row yet.
