# D0=1LF ordinary regions: independent source certificates

## Current result (2026-11-29)

All **206/206 ordinary-region certificates** have now passed original-source Lean 4.36.0-rc2 CI in 16 independent shards: [run 46191524626](https://github.com/FlareZ123/bb6/actions/runs/46191524626). Every matrix job succeeded, and each ordinary-bank audit accepted its shardN_checked conjunction. The source closure compiles the generated region, Block-FAR, sparse-width-four, graft, and late-query modules against the checksum-pinned original coverage source. The run published 16 compiled-closure artifacts, each with a module/source/import/olean identity manifest.

This supersedes the older 150/206 local-only status below. The four late traces and five width-four adapters are included in the successful 206-region source run. The 206 regions form the complete ordinary complement of the nine-node exceptional spine; the two exceptional leaves are 2265 (source accepted) and 3506/F067 (not yet source accepted: runs [46210803490](https://github.com/FlareZ123/bb6/actions/runs/46210803490) and [46212811692](https://github.com/FlareZ123/bb6/actions/runs/46212811692) ended during monolithic startup compilation; run [46230397959](https://github.com/FlareZ123/bb6/actions/runs/46230397959) stopped on ambiguous BlockFAR module resolution; run [46230587734](https://github.com/FlareZ123/bb6/actions/runs/46230587734) compiled all startup chunks and joins but was interrupted in the wrapper's redundant intermediate axiom print. The workflow now selects Agent13's BlockFAR and removes redundant intermediate axiom prints; the 186-form terminal chain is split into 13 modules. run 46231795241 compiled the startup wrapper but was interrupted while compiling shared dependencies, so the next F067 attempt reuses the source-accepted ordinary-shard-0 330-module closure; full-root and aggregate audits remain mandatory).

**Scope:** the ordinary obligations are source accepted, but this alone is not yet the complete D0=1LF branch Cover, the full Raw139 parent, a Canonical38 reduction, or a BB(6) proof. Parent assembly must combine these 16 exact artifact closures with the F067 closure and the conditional spine. The workflow's aggregate mode now performs that assembly: it regenerates the exact shard sources, merges manifests only when duplicate module identities match, constructs the 206-entry CheckedAudits, and compiles the final branch theorem.

## Previous local checkpoint (2026-11-28; superseded by 206/206 CI)

The existing conditional nine-split spine has passed original-source CI
(run 46151793808, artifact 15265739265). Leaf 2265 is already unconditionally
source accepted. At this checkpoint, 150 of the 206 ordinary-region
obligations had local certificates, each with a literal-table Lean theorem
BB6.Agent3D0LF1Ordinary.coverR<i> of type
Cover (WeightedBound 148142) pR<i>.

Selection: all plan regions with at most 600 nodes before the saved grafts.
150 regions, 12,150 original nodes; 188 original open leaves, including
one 24-way saved graft; 182 Block-FAR proofs after grafting. Every one of
the 196 generated source modules (46 Block-FAR, 150 tree) compiled with Lean
4.36.0-rc2 in 134.47 seconds on four local workers, using the actual
original-source compiled dependency closure from artifact 15175093456.
All 150 Cover axiom audits reported only the standard Lean axioms.
This was local kernel acceptance with original compiled imports, not
a new full-source CI run or a complete parent theorem.

The replay partition reproduced the exact SHA256
ccfb2890cd09d3d41a79b30d58ab46f8407bc9aa721447c5ad3a49522f592bfb.
The independent region generator uses the saved census rather than
rediscovering witnesses. Crucial correction: saved one-split graft
children are indexed by **numeric transition code**; the ordinary
tree/Lean byMove order is write, direction, next state. The generator
explicitly permutes the children. In particular, graft 2237 failed
under naive zip and all eight block witnesses passed under numeric
indexing. Lean checks every exact graft, so a wrong order cannot
silently certify a false result.

Reproduce the earlier local subset from the repository root:

~~~sh
P=im-results/agent3-raw139-e1-zeroRD
g++ -O3 -std=c++17 im-results/agent48-raw139-e0-0re/replay.cpp -o /tmp/d0lf1-replay
/tmp/d0lf1-replay 100 2 7 24 11 24 14 24 22 16 24 13 24 24 > /tmp/d0lf1-partition.json
# plan: existing artifact 15265488529, or regenerate with plan-two-exception-spine.py
PYTHONPATH=im-results/agent48-raw139-f1-oneRA python3 "$P/emit-d0lf1-regions.py" /tmp/d0lf1-partition.json /tmp/raw139-d0lf1-spine.json "$P/census-d0lf1.json" /tmp/d0lf1-regions --regions small:600 --cap 600
# Compile D0LF1R<i>.lean roots against original PackedPrefixAudit,
# BlockFAR2, BlockFARBridge and their exact source dependencies.
~~~

The remaining 56 ordinary regions at this earlier checkpoint contained most
of the original tree mass. Four long final-hole traces had independent
exact source-imported local Lean certificates, emitted by
emit-d0lf1-late.py:

| Open index | Successful moves | First hole | Chunks (≤4000 moves) |
|---|---:|---|---:|
| 1101 | 148136 | C1 | 38 |
| 1106 | 134470 | C1 | 34 |
| 2775 | 11175 | E0 | 3 |
| 2962 | 31937 | E0 | 8 |

All 83 segment theorems and four BB6.Agent3D0LF1Late.H<index>.cover
theorems compiled locally in 43.65 seconds with Lean 4.36.0-rc2 and
the original accepted compiled dependencies from artifact 15175093456.
The checked and cover exports used only propext, Classical.choice and
Quot.sound; the exact reached exports used propext and Quot.sound.
This was local kernel acceptance of the actual source imports, not a new
full-source CI closure.

Five width-four leaves (239, 240, 1199, 1417, 2200) had exact sparse-automaton
nonhalting proofs, locally kernel accepted against the original compiled
dependency closure. The dense width-four checker exceeded the local 4 GiB
memory limit, so emit-sparse4.py specializes the existing archived
width-eight sparse checker and the ordinary-region generator emits thin
.proven adapters. These local certificates are now included in the
206-region CI run above.

No claim that the complete D0=1LF branch, full Raw139 parent, or BB(6) is
solved follows from this historical local checkpoint.
