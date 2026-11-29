# Raw132 E0=0RF / F0=1LA branch

**Intermediate result: complete candidate bank; full Lean Cover not yet accepted.**
This is distinct from RFLE F1=1LA. Agent 47 owns this branch, Agent 20 owns
RFLC and RFLE, Agent 2 owns the remaining E0 cylinders.

Exact prefix: `1RB---1RC---0RD---0RE---0RF---1LA---` (25^6 literal completions).
Run accepted Raw133 scanner:
```sh
./discover 1RB---1RC---0RD---0RE---0RF---1LA--- 6 10000 6 - - F0-1LA
awk '{print NR-1,$1}' F0-1LA.open > F0-1LA-input.txt
./ngram 10 < F0-1LA-input.txt > F0-1LA.ngram 2> F0-1LA.remaining
python run42.py < F0-1LA.remaining > F0-1LA.run 2> F0-1LA.final
./ngram 11 < F0-1LA.final > F0-1LA.extra-ngram 2> F0-1LA.after-ngram
cat F0-1LA.ngram F0-1LA.extra-ngram > F0-1LA.all-ngram
cat F0-1LA.run extra-run.txt > F0-1LA.all-run
```
Scanner output: 417505 nodes (308444 cycle, 84067 last-hole, 17396 split,
7598 open). 6916 NGram <=10, 672 run42, one NGram11 (7528), nine extended
block witnesses in extra-run.txt. The last three asymmetric block2 witnesses
each independently rediscover 19882 pairs, reduced by the existing
minimize132.py to 3046 pairs, 312 left/393 right states. Symmetric
(4,5,3,1,1) both sides had 37109 pairs, reduced to 4952.
Block2 means `discover(t,"block",p[:5],max(20000,n+1),right=("block",p[5:]))`.

Last-hole maximum query 7288; the exact cut therefore targets bound 10000,
not 3000. B1 is the initial query at step 7; 12 immediate cycles, 12 other
children. Candidate count does not establish a Cover.

Hashes:
- TSV bbc9bc011ba0d1ba6a9250ca94453d0bd8ecad2ac269d59d20fe4cd263d4d70b
- NGram10 7ce0727500b1662bc2678c348fd8e90b287b6dc0d32bf8597e462ef8b5ad0cf0
- ordinary run b4f9d5ce4658af88d77c098e82f7b67b9ba220ada396aaf662df49705fd10b99
- combined NGram ce1b825272e3e4a9254e860fbfe7303dd61b45d1377af404fed2952040e2b161
- combined asymmetric run 7afedeade84f28caa08e290abf5fb457603e147e0ca5fad46e2c48e0f7c070ee

Pinned dependencies: Raw133 scanner artifact 15297282276 (run 46228796517),
Raw13 artifact 15220979453 (run 46037817669), Raw30 packed artifact
15296893754 (run 46227430444); use the archived raw132-packed-tools.tar.gz
from the Agent20 directory for emitter, minimizer and run42. NGram source
same as accepted RFLE proof.

BitsetBiDFA.lean: **locally Lean 4.36.0-rc2 kernel checked general soundness
theorem** against exact source-accepted FastBiDFA dependency blob
6d31e7e2f081eac524a9c7bb8bd33e55bc1dfd7f. The checked relation uses a
literal Nat bitset and enumerated members; equality with their union of
powers of two is checked before transition closure. The general
`never`, `inv_step`, `live` axioms are propext, Classical.choice,
Quot.sound only. It adds no external computation axiom.
FastBiDFAChunks.lean similarly checked exact generic row slicing
composition. These are checker improvements, not new raw-family
Cover acceptance. The large concrete bitset witness and full cut are
under compilation. The first trie-DAG row-wise proof exceeded the
local 4 GiB memory budget.
