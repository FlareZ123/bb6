# Raw30/0LB/0LD — exhaustive proof composition

The target is the entire literal cylinder `1RB---1RC0LD0RD0LB1LB---------------` (C1=0LB, B1=0LD). This is a child of the retained Raw30 family, not a roster removal. The next unassigned query is D1 at step 7, with four introduced states.

**Complete local Cover:** all 452 generated modules (19 DFA and 433 tree modules) and the root wrapper compiled successfully with Lean 4.36.0-rc2. The theorem `BB6.Agent32Raw30ZeroLD.cover` proves `WeightedBound 1000 m` for every `m` compatible with the literal cylinder, with exactly `[propext, Classical.choice, Quot.sound]`. This is a complete cylinder proof, not a global roster decrement.

## New checked infrastructure

`FastCut.lean` (in the archived source) proves `BB6.Agent32FastCut.checkCodes_sound`: a successful flat-table check yields both the original canonical cut check and the closed-cut predicate. The proof uses exact table refinement and original canonical semantics. `cover_of_checked` removes the residual alternative via the empty residual theorem and proves WeightedBound for every compatible literal completion. `queryFast_sound` eliminates the expensive delay enumeration when n+6 ≤ B: all admitted initial delay lengths belong to List.range 6. All these proofs were compiled locally with Lean 4.36.0-rc2 and the original dependency closure from artifact 15220979453. The final printed axioms for checkCodes_sound and cover_of_checked are exactly [propext, Classical.choice, Quot.sound]. No native_decide or sorryAx.

The literal subbranch's support, initial move and no-assigned-halt proofs are also checked. The final aggregation wrapper and all 19 certificate modules and 433 tree modules compiled without errors.

## Exact discovery and reproducibility

The initial scan has 70,933 nodes: 434 open, 8,573 last-hole halters, 57,118 side cycles, 1,852 state closures, 2,956 splits. The largest discovered weighted halting count is 95 (diagnostic only). All 434 open leaves received candidates: 423 asymmetric n-gram invariants, 11 run/block DFA invariants. Rather than trusting the discovery algorithm, each is converted into an exact sparse FastBiDFA certificate with a kernel-checked safe theorem at bound zero.

The source archive [zeroLD-tools.tar.xz](zeroLD-tools.tar.xz), SHA256 7c8d039b383fab22937ad1d0130956349b1424f2c9d56956968fa12181c87c2a, includes the flat-table Lean proofs, portable scanner, exact DFA discovery, tree emitter, build driver, literal parent proof and root wrapper. Unpack into a working directory containing `deps/`, the exact original dependency artifact (15220979453; SHA256 834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2). Run with Lean 4.36.0-rc2 available:

```sh
tar -xJf zeroLD-tools.tar.xz
g++ -std=c++17 -O3 discover.cpp -o discover
g++ -std=c++17 -O3 ngram.cpp -o ngram
./discover '1RB---1RC0LD0RD0LB1LB---------------' 500 8 zeroLD
./ngram 10 10000 < zeroLD.open > zeroLD.ngram 2>zeroLD.remaining
python run42.py < zeroLD.remaining > zeroLD.run 2>zeroLD.final
test ! -s zeroLD.final
export LEAN_PATH=.:deps
lean -o FastCut.olean FastCut.lean
lean -o Raw30ZeroLDBase.olean Raw30ZeroLDBase.lean
python emit_zeroLD.py proof 600
LEAN="$(command -v lean)" python build_proof.py proof
cp Raw30ZeroLDRoot.lean proof/
(cd proof; LEAN_PATH=.:..:../deps lean -o Raw30ZeroLDRoot.olean Raw30ZeroLDRoot.lean)
```

Expected discovery SHA256:
- zeroLD.tsv: 4035c464c17a3e68fcc830c380056931df8f0009df825eb3c49edcebaaa64cda
- zeroLD.open: 4785dff53e7f050ca5610c6504a03f4833d296ffd2c8ed49b85cab0c341512a7
- zeroLD.ngram: af6a0561d90fcded12965b4053be0944e170beadac45eee3e22ea02b137b80f6
- zeroLD.run: 9fbd5f3803e765c6f60e37af3f3f7ea531b11937db9b2d83e93bf98bd47d3448

Sharding ensures that parent split proofs combine child proofs by exact canonical moves rather than replaying descendants in the kernel. For the superseding three-child refinement, see [PackedBulk.md](PackedBulk.md). The earlier checked [Raw30ZeroLBRefine.lean](Raw30ZeroLBRefine.lean) imports the complete child Cover, checks the ten immediate side cycles and proves a conditional 0LB refinement at every B ≥ 1000. Exactly nine canonical child cylinders remain (B1=0LA, 1LA, 1LC, 1LD, 1RD, 0LE, 0RE, 1LE, 1RE); their checked literal mass is 3,173,828,125 of 6,103,515,625. Compile it after the root wrapper with `LEAN_PATH=.:proof:deps lean -o Raw30ZeroLBRefine.olean Raw30ZeroLBRefine.lean`. The exported refinement theorem has the standard axiom profile. The preceding 2,028-residual parent refinement and Canonical38 remain unchanged.
