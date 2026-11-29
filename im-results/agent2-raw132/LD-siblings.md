# Raw132 E0=1LD, E1 siblings: candidate frontier

At 2026-11-29 09:16 UTC Agent 2 has explored the remaining nine E1 siblings beyond the earlier LDLC candidate. This is **untrusted discovery**, not a Cover theorem. The root E0=1LD is `1RB---1RC---0RD---0RE---1LD---------` and its next first hole is E1 at step 6. Fourteen immediate translation-cycle witnesses, ten deeper children.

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

Discovery uses depth 6 and horizon 10000 (cut5 unless E1 introduces F, then cut6). Each residual listed in `LD-residuals.tsv` has also resisted a horizon 1,000,000 side-cycle scan. IDs are zero-based indices into the respective open file. 19 have one remaining transition hole, one has two. They are not known to halt or diverge.

To reproduce, use Agent20's scanner and ngram/run42 as in prepare_ldlc.sh. Construct each child by replacing E1 in the root, choose cut5 or cut6, invoke discover with depth6, number .open lines using awk NR-1, run ngram 10, run42 on remaining, then ngram 12 on run42 failures. No generated proof or source-level validation is yet claimed for these nine siblings. LDLC source check was dispatched as run 46245989776.

Next: target the 20 residual cylinders by richer invariant abstractions, and build a proof for already exhausted 0LF using the same packed checker. Compose a kernel-checked E0=1LD Cover only after all ten branches are closed.
