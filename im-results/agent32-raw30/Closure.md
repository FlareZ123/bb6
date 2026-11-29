# Raw30: closing 39 residual cylinders

The original depth-three cut is extended by 39 exact cylinder proofs. Thirty-two direct nonhalting certificates use asymmetric NGram; three use FAR with explicit automata. Four complete weighted-1000 subtree Covers contain 6,645, 5,661, 5,805 and 5,013 tree nodes. The strengthened theorem BB6.Agent32Raw30.parent_refinement, frontier_count = 2040 and frontier_mass = 37070312500 were compiled locally using Lean 4.36.0-rc2, with [propext, Classical.choice, Quot.sound] only. None is an unconditional Raw30 parent Cover.

The four exhaustive roots (spaces omitted between instructions) are:
- 1RB1RD1RC0RD0RD0LA1LB---------------
- 1RB0LB1RC1RC0RD1LA1LB---------------
- 1RB1RC1RC0LA0RD1LB1LB---------------
- 1RB0LD1RC0LA0RD1LB1LB---------------

The archive closure-tools.tar.xz (SHA256 3b233e2c9db701eb59f19d673c19eb5dbb46a5e635e6ec79f486e1e80f22c6b5) includes the generators, exact direct-certificate inputs, closure manifest and optional checker adapters. Discovery is untrusted; generated proofs use exact table compatibility and source checkers.

## Reproduction

Use original canonical-cut dependency artifact 15220979453, SHA256 834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2 (DEPS), and original packed source artifact 15267729511, SHA256 4bcb1a03a98e468b44bb828053dafbb48d5ad038647bc67a1aac63f1d0412701 (PACKED). Shared Lean sources are byte-identical. In a scratch directory:

```sh
cp "$REPO/im-results/agent32-raw30/"{discover.cpp,Raw30Base.lean} .
cp "$REPO/im-results/agent46-raw131/Raw131Adapter.lean" .
cp "$PACKED/AsymNGram.lean" .
tar -xJf "$REPO/im-results/agent32-raw30/closure-tools.tar.xz"
g++ -std=c++17 -O3 -I "$REPO/im-results/agent32-linear-side-cycle" discover.cpp -o discover
./discover -1 500 3 root3
cp discover.cpp full.cpp
g++ -std=c++17 -O3 -I "$REPO/im-results/agent32-linear-side-cycle" close_easy.cpp -o close_easy
./close_easy root3.tsv 500 20000 easy3.tsv
python emit_closed.py easy3.tsv closed3
python emit_direct.py root3.ngram hard3.txt hard3.far .
export LEAN_PATH=".:$DEPS"
lean -o Raw30Base.olean Raw30Base.lean
lean -o Raw131Adapter.olean Raw131Adapter.lean
lean -o FastCut.olean FastCut.lean
lean -o AsymNGram.olean AsymNGram.lean
lean -o Raw30Direct.olean Raw30Direct.lean
(cd closed3; export LEAN_PATH=".:..:$DEPS"; for f in *Base.lean *K*.lean *Cover.lean; do lean -o "${f%.lean}.olean" "$f" || exit 1; done)
python emit_improved.py root3.tsv improved3 closures3.manifest
(cd improved3; export LEAN_PATH=".:..:../closed3:$DEPS"; for f in Raw30Kid*.lean; do lean -o "${f%.lean}.olean" "$f" || exit 1; done; lean -o Raw30.olean Raw30.lean)
```

FastCut uses the coarse delay bound already available in prior Raw59QuickWeight work. PackedCut, PrefixCut and TableCut are locally checked adapters; no runtime improvement is claimed. Recompile PackedZipper, PackedCycle and Raw59QuickWeight from the packed source artifact before compiling those optional adapters. A larger depth-four candidate is still unchecked. No CI acceptance or global roster decrement is claimed.
