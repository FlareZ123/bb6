# Raw132 RFLE F1=0LF complete weighted Cover

Exact cylinder `1RB---1RC---0RD---0RE---0RF---1LE0LF`. The complete 32,305-node subtree has 598 NGram and 13 run/block leaves. On 29 November 2026 08:19Z all 164 generated Lean modules finished successfully using Lean 4.36.0-rc2 and the pinned original source-accepted dependencies in [RFLE.md](RFLE.md). Root theorem `BB6.Agent20Raw132RFLE0LF.cover` proves `∀ m, compatible parent m → WeightedBound 3000 m`; root checked_pair verifies both packed-cut checker soundness and closedCut. [Raw132RFLE0LF.lean](Raw132RFLE0LF.lean) explicitly wraps it as a Cover for FAR.fromCodes [7,24,11,24,13,24,17,24,21,24,18,20]. Both theorem axiom audits returned exactly [propext, Classical.choice, Quot.sound].

Rebuild the exact prior scanner/candidate inputs using RFLE.md; three SHA256s full.tsv, ngram, run matched that dossier. All three downloaded dependency archive SHA256s matched original records (Raw30: 048da5765560fcc69f48c4ef82e2e5d99e52d1ccd2f30f10ba95afe223a95da3).
```sh
python emit_packed132.py --move 0LF --out proof0LF --prefix Raw132RFLE0LF --chunk 1200
python build132.py proof0LF 4
LEAN_PATH=proof0LF:packed:deps "$LEAN" -o Raw132RFLE0LF.olean Raw132RFLE0LF.lean
```
Generated root source SHA256 8f239945a2d13433e913fbdf69e355c0e8da8b5a96802e58e76c76072adeeb33. Ordered source digest inventory `(cd proof0LF; sha256sum $(sed 's/$/.lean/' order.txt))` SHA256 4f106224a9606fceee7049019862324d4bc27769f72e91d3af8abcf84be66020. Wrapper SHA256 2f845edb4eea05c2df46f27833b54af6dec895a16e9a5991708bb60e5b6e6178.

This is a local kernel proof against authenticated source-artifact objects, not a new transitive CI receipt or a whole Raw132 parent. It removes 9,765,625 literal completions from this branch's residual obligations, subject to integration. The outstanding RFLE F1=1LA and 1LF cylinders remain; Agent47 has an independent 1LA CI gate, Agent20 is compiling 1LF.
