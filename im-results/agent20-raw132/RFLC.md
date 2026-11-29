# Raw132 E0=0RF, F0=1LC compiled generated Cover

Exact six-hole cylinder `1RB---1RC---0RD---0RE---0RF---1LC---`. Full depth-6 exact first-query cut at limit 10000 has 204,913 nodes: 2,782 open, 36,551 last-hole, 157,042 cycles, 8,538 splits. Largest last-hole query step 985. All 2,782 open leaves have candidate invariants: NGram through order10 gives 2,650; the existing run/block method covers the remaining 132. No remaining discovery residual.

The entire 1,057-module generated cut compiled in [run 46242733445](https://github.com/FlareZ123/bb6/actions/runs/46242733445), and the root `BB6.Agent20Raw132RFLC.cover` reported only propext, Classical.choice and Quot.sound. The final [literal-table wrapper](Raw132RFLC.lean) failed after the root compiled because its absolute path was outside Lean's current root directory. This is a completed generated proof build, not yet an accepted literal-wrapper consumer. The original artifact is 15303563509, ZIP SHA256 `cad71032428bd864856871e38f735d4a9b2981e1fa1ec6f4f8649762dee2bbab`. [RecoveredPair.md](RecoveredPair.md) gives the recovery path without re-running the 1,057 modules. This exact branch represents 25^6=244,140,625 literal completions; no global roster decrement follows.

SHA256s: TSV 8dd8e00a1f2dcaff931a8c218ac1e1ec1b57585584e516a68a24cfaa6943381c; ngram 0af3e8b4ff5ebe664a5eee8c920d99de717bce58b41ae8863a997366ae9383e8; run ca1f3baa05affa6558531e3752f11380a846bab01be3a86aeb351afa6f5adc7d.

Reproduce with the dependency artifacts and setup of [RFLE.md](RFLE.md):
```sh
./discover 1RB---1RC---0RD---0RE---0RF---1LC--- 6 10000 6 - - F0-1LC
awk '{print NR-1,$1}' F0-1LC.open > F0-1LC-input.txt
./ngram 10 < F0-1LC-input.txt > F0-1LC.ngram 2> F0-1LC.remaining
python run42.py < F0-1LC.remaining > F0-1LC.run 2> F0-1LC.final
python emit_packed_general.py --tsv F0-1LC.tsv --tables F0-1LC-input.txt --ngram F0-1LC.ngram --run F0-1LC.run --move ALL --out proofF0LC --prefix Raw132RFLC --bound 3000 --chunk 1200
python build132.py proofF0LC 4
LEAN_PATH=proofF0LC:packed:deps "$LEAN" -o Raw132RFLC.olean Raw132RFLC.lean
```
The general emitter is a two-line patch to the archived emitter: remove the `root.slot==11` condition, and select `node=root` when move=ALL rather than the designated child.
