# Raw132 E0=1LD, E1 siblings: candidate frontier

The nine E1 siblings beyond LDLC have 20 discovery residuals. **Two of those, 0RF residual 805 and 1LA residual 2605, now have exact all-parameter growth recurrences locally Lean-kernel checked against the unchanged projected zipper definitions and sweep lemmas.** Original-source bridge acceptance and the child Covers remain outstanding. The other 18 residuals remain unresolved. The table below preserves the original discovery counts, not a current count of mathematically open leaves. The root E0=1LD is `1RB---1RC---0RD---0RE---1LD---------` and its next first hole is E1 at step 6. Fourteen immediate translation-cycle witnesses, ten deeper children.

| E1 | open | NGram <=10 | run42 | extra NGram <=12 | residual |
|---|---:|---:|---:|---:|---:|
|0LE|5987|5496|490|0|1|
|0LF|5458|5265|193|0|0|
|0RF|4880|4564|315|0|1|
|1LA|7755|7282|469|1|3|
|1LB|6216|5956|258|1|1|
|1LC|1561|1529|32|0|0|
|1LE|15660|14300|1353|0|7|
|1LF|16430|15796|631|0|3|
|1RE|16572|16276|293|0|3|
|1RF|8313|7967|344|1|1|

Discovery uses depth 6 and horizon 10000 (cut5 unless E1 introduces F, then cut6). Each residual listed in `LD-residuals.tsv` has also resisted a horizon 1,000,000 side-cycle scan. IDs are zero-based indices into the respective open file. 19 have one remaining transition hole, one has two. Except for 0RF/805 and 1LA/2605 below, their verdicts remain unresolved.

To reproduce, use Agent20's scanner and ngram/run42 as in prepare_ldlc.sh. Construct each child by replacing E1 in the root, choose cut5 or cut6, invoke discover with depth6, number .open lines using awk NR-1, run ngram 10, run42 on remaining, then ngram 12 on run42 failures. No generated proof or source-level validation is yet claimed for these nine siblings. LDLC source check was dispatched as run 46245989776.

## 0RF residual 805: exact positive recurrence

Literal partial table `1RB0LE1RC---0RD1RE0RE1LF1LD0RF1LB0LA` has only B1 unassigned. In the nearest-first zipper convention of SweepPumping, with the scanned bit in the left list, put C(n) = (A, [1], 0 1^(8+12n)). The blank prefix reaches C(0) in 53 primitive moves. The exact recurrence is

    C(n) --(260+204n)--> C(n+1).

[Raw132RF805.lean](Raw132RF805.lean) proves the entry and the recurrence by six arbitrary-tail block transfers of cost 20n,48n,20n,48n,20n,48n, interleaved with seven fixed computations of cost 9,19,44,51,52,22,63. Each local transfer is a definitional equality for **arbitrary** untouched tails; the six sweep induction applications eliminate any repetition-count cutoff. No B1 query occurs. Lean 4.36.0-rc2 locally accepted the exact projected recurrence against a fixture reproducing the original Z0/move0/step0/run0/join0/rep/sweepL/sweepR definitions and proofs, with growth axiom profile [propext, Quot.sound]. The source module also invokes the repository's existing never_of_growth theorem to obtain NeverHalts for every compatible completion; this final bridge has not yet been compiled against the full original dependency closure. No child Cover or Canonical37 decrement is claimed.

## 1LA residual 2605: two synchronized blocks

Literal partial table `1RB0LA1RC1LE0RD0RF0RE1RF1LD1LA---0RA` has only F0 unassigned. Let D(n) = (A, [], 0000111 (0111111)^n 0 1^(11+3n)). The authentic blank entry is 186 primitive moves, and

    D(n) --(202+68n)--> D(n+1).

[Raw132LA2605.lean](Raw132LA2605.lean) contains four arbitrary-tail transfer identities (costs 11n,5n,17n,35n) and five fixed segments (16,14,56,59,57 moves). The arbitrary tails may include the other repeated block; hence no dependence on finite tests of the common exponent. The final tape uses the existing rotate lemma and a triple-one commuting identity. Lean 4.36.0-rc2 locally accepted the projected recurrence against the same fixture, including the original rotate lemma, with only propext and Quot.sound. The compatible-completion bridge is written but awaits source closure.

Next: source-accept both modules using the existing shared closure pipeline (805 run 46254406185), consume 805 in the 0RF child tree, target the two remaining 1LA residuals and the other 16 leaves, and build a proof for the discovery-exhausted 0LF using the packed checker. Compose E0=1LD only after all ten children are covered.
