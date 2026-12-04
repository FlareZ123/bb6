# Raw30 / ZeroRE / 1LD row 66 — complete candidate Cover

Status: **accepted original-source Lean proof** in workflow run 47249601268 (successful at source 438453d5121160de1838342aff7505ce04b87620), artifact 15797946237, ZIP SHA-256 30c6ff6a7e2b13997cb9da631a98690690ef16b867a310a433ad846ccc8ef410. Finite inductive block-pair closure independently reproduced by the C++ and existing JS searches. This supersedes the need for expensive affine or fixed-pump witnesses for this row, without invalidating those earlier results.

Exact parent: `1RB1LF1RC0LB0RD0RE1LB---1LD0RA1RE---`, holes D1 and F1. The source discovery records the first D1 query at ordinary-step count 632. The four ordinary D1 assignments 0LF, 0RF, 1RA, 1RF reach F1 at 636, 633, 634, 633 respectively. The other 20 choices admit finite closed block-pair relations, with F1 arbitrary. Nineteen use width 2 and depth 1 on each tape side; 1LC uses width 7 and depth 2 (96 joint states). The 13 formerly unclassified branches have the following exact joint-state counts:

| D1 | Joint states |
|---|---:|
|0LB|180|
|0LC|188|
|0LD|196|
|0RA|184|
|0RB|212|
|0RD|224|
|0RE|212|
|1LB|180|
|1LE|232|
|1LF|180|
|1RC|196|
|1RD|224|
|1RE|196|

For the six earlier affine/pump candidates with width 2, the counts are 0LA 196, 0LE 232, 1LA 196, 1LD 184, 1RB 180, 0RC 264. The 1LC cycle is known; a compact block certificate avoids an external artifact dependency. These are closure checks, not bounded simulations: the relations retain the two adjacent block abstractions, current block, control state and entry direction, and close every allowed block exit and predecessor edge. The generator is untrusted; the existing BlockPair Lean checker proves all-time nonhalting from the blank tape.

The accepted theorem `BB6.Agent32Raw30ZeroRELDLate66Cover.cover : Cover (WeightedBound 650) parent` joins every assignment to D1, including the immediate halt, and all F1 completions. All 625 syntactic completions are covered. The five bounded branches use exact replay and the existing terminal-delay lemma; no halting count exceeds 636 ordinary steps. No global root count or BB(6) value is changed by a local row closure.

Reproduce via existing manual workflow `agent32-raw30-ld66-sweep.yml` with groups `["66Cover"]` and the commit containing this dossier. The new build script compiles width-specialized original BlockPair soundness, runs the existing certificate generator, and invokes the existing late-cover source generator. The final theorem and dependency artifacts are accepted; use the pinned artifact above. The repeated checks of the seven previously identified cases are solely to produce one cheap self-contained parent proof.
