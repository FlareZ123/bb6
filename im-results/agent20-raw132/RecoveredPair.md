# Raw132 paired recovery and exact RF frontier

The two original-source generated Cover builds completed their mathematical compilation before an administrative wrapper failure:

| Cylinder | Checked modules | Source run | Preserved ZIP |
| --- | ---: | --- | --- |
| F0=1LC | 1057 | 46242733445 | 15303563509 |
| F0=1LE/F1=1LF | 302 | 46250634204 | 15307130898 |

Both logs print the generated root `cover` with only propext, Classical.choice and Quot.sound. Both final wrappers then failed because the input source was outside Lean's current root directory. Do not repeat the scans or all generated builds just to repair that wrapper. [recover_pair.py](recover_pair.py) binds the original ZIPs to their API-reported SHA256 digests, checks module inventory and restores the source and objects. [recover_pair.sh](recover_pair.sh) imports them into the original Raw132 context and audits the new join. Artifact retention is finite; the original packed generator and discovery inputs remain in this dossier.

## Proposed new mathematical consumer

[Raw132RecoveredPair.lean](Raw132RecoveredPair.lean) inserts LC directly into the exact F0 cut and inserts LF into the authentic F1 query after F0=1LE. It claims an exact 11-residual RF cut: five remaining F0 children and six F1 children under 1LE. At any B≥3000 its theorem `root_cover` combines those 11 residual Covers with the nine other E0 obligations. It consumes whole disjoint cylinders of sizes 25^6 and 25^5, respectively, not individual completed tables. The new consumer and literal wrapper audit are **uncompiled pending [run 46259189005](https://github.com/FlareZ123/bb6/actions/runs/46259189005)**, dispatched from commit `29c2909e2161e3d9bdfd36a8df017545f8ba1e39`. This is not a full Raw132 Cover or a global roster decrement.

The previous compact RFLE source accidentally placed the 1LA bounded leaf at position 5 (0LF), leaving position 12 (1LA) unresolved. This is repaired in Raw132RFLE.lean; the full module still needs its other local generated dependencies restored before it can be claimed accepted.
