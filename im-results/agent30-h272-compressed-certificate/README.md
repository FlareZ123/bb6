# H272: independently checked compressed initial prefix and final stretch

**Status:** two concrete endpoint-to-endpoint reachability theorems, not a complete blank-to-halt proof. Uses Agent33's arithmetic map and affine word checker. No new global Cover or machine decision.

The pinned upstream [final_stretch_J.sh](https://github.com/Yeyito777/bbchallenge-discoveries/blob/3b96086164e96262122e230006869938cc01b294/bb6-holdout/bb6-orbit/certs/final_stretch_J.sh) proposes merged reset state (22,2166395068749415480946728222). The exact Lean theorem `H272FinalStretch.checkedPath` proves `Rch (22,2166395068749415480946728222) (1083197534374707740536733690,1083197534374707740536733693)`. This is the actual published final stretch, not an invented test point. Its proof does not assume the upstream orbit result. Its start still needs to be reached from (6,1).

The new `H272DRun.lean` proves the closed form for a run of k D letters:
a_k=(a+6)2^k−6, b_k=b−(a+6)(2^k−1)+3k. For a≥6, the D guard at k−1 implies every earlier guard because a increases and b decreases. Thus a whole D-run over an affine interval can be validated at two endpoints without expanding the D letters. `H272FlatRLE.lean` composes RLE words and repeated reset cycles, checking all repetitions symbolically. The generator is untrusted.

Locally generated 1,791 blocks, 40,223,566 macro applications (generator accounting only; the theorem asserts existence, not exact count). Nine proof files (200 blocks per file, final partial file) and final composition compiled with Lean 4.36.0-rc2, `decide +kernel`, no native_decide. Printed axiom profile for all checkedPath declarations and RLE soundness: propext, Classical.choice, Quot.sound. Nine files took 38.77s combined, final composition 0.29s; max observed RSS 896,480 KB. Pilot of first 20 blocks: expanded checker 4.92s, RLE 0.85s. Local pinned dependency source hashes: H272RankBound.lean ba71724d6e63ca30445bfa9d67c80d462f68b3ee; H272Affine.lean a0cfe3688fb2d923ea73c87a06a400885d46c123. No full upstream Rocq rerun.

Reproduce: copy those two Agent33 files and the Lean sources here to one directory, set LEAN_PATH=., compile H272RankBound, H272Affine, H272DRun, H272FlatRLE, H272FinalStretch0..8, H272FinalStretch in that order. `node generate.mjs` regenerates the terminal certificate sources; alternatively specify start-a start-b end-a end-b prefix output-directory. The generator's discovery heuristics and rank clipping are not part of the proof. The committed generated files are compared with locally checked blobs before acceptance.

**Numeric checker:** H272PointRLE uses the actual aStep projection for non-D single-point moves; H272EndpointRLE evaluates branch tests and transformations numerically at two endpoints, proving interval soundness by affine interpolation and congruence preservation. H272NumericRoute combines these with the same RLE block format. All three soundness modules compiled locally with standard axioms only. On the first 1000 blocks of the published initial prefix, checker time decreased from 23.14s (flat RLE) to 15.57s (numeric). The generator now discards small-state repeat candidates whose affine slope fails to return rather than aborting; optional batch, part and checker arguments follow the output directory. The existing terminal defaults are unchanged.

## Checked initial prefix

The upstream [RESULT.md](https://github.com/Yeyito777/bbchallenge-discoveries/blob/3b96086164e96262122e230006869938cc01b294/bb6-holdout/bb6-orbit/RESULT.md) prefix gate is independently kernel-checked here: H272InitialPrefix.checkedPath : Rch (6,1) (6,6440847205). The generator produces 24,166 RLE blocks and 1,780,810,218 macro applications (generator accounting, not a certified exact count). All 25 source modules and their final composition were compiled with Lean 4.36.0-rc2 and only standard axioms. Peak compiler RSS approximately 1.3GB per job. For compact storage, deterministic generation recipe and all 26 checked Git blob hashes are supplied; the bulky generated prefix part files are not checked into Git. The committed generator independently reproduced every local blob hash.

Reproduce in the same dependency directory:
```sh
node generate.mjs 6 1 6 6440847205 H272InitialPrefix . 50 1000 H272NumericRoute
while read -r hash file; do test "$(git hash-object "$file")" = "$hash" || exit 1; done < initial-prefix.blob-hashes
for f in H272PointRLE H272EndpointRLE H272NumericRoute; do lean -o "$f.olean" "$f.lean" || exit 1; done
for i in $(seq 0 24); do lean -o "H272InitialPrefix$i.olean" "H272InitialPrefix$i.lean" || exit 1; done
lean H272InitialPrefix.lean
```
The theorem uses kernel reduction, not native_decide. The prefix and final stretch are disjoint: the route from (6,6440847205) to (22,2166395068749415480946728222) remains unproved in Lean.

## Rank-only shortcut is false

[H272BarrierObstruction.lean](H272BarrierObstruction.lean) proves a structural obstruction to replacing the intervening certificate by a universal rank-and-reset-residue argument. The deterministic arithmetic map contains the exact nonreset word D,U,D,V:
```
(a,2a+18) -> (2a+6,a+15) -> (a+2,2a+26)
            -> (2a+10,a+21) -> (a+8,2a+34).
```
For a>=14 and a=2 mod 4 this repeats indefinitely. The closed-form D-run pulls the ray back to reset seeds
```
(z, (z+6)(3*2^k-1)+6-3k), z=6 or 22.
```
For z=22 take k=0 mod4; for z=6 take k=3 mod4. These are actual images of X and W respectively, with invariant-preserving predecessors, not merely arbitrary states satisfying parity. At arbitrarily high rank each reset branch therefore has a seed with unbounded reachable rank. Determinism and strict rank growth imply no macro terminal can be reached from these seeds. This is an unbounded arithmetic theorem, not a claim that any seed is reached by the genuine blank orbit, not a new source-machine decision, and not a refutation of the published H272 halt.

All four printed axiom profiles in this module contain only propext, Classical.choice, Quot.sound; exact local source blob 45a833a912e44136891c959f129cf51f19ad7908. Compile after the numeric evaluator modules. A finite reset-basin search near the terminal checkpoint did not provide universal merging; the formal counterexample above rules out the stronger global rank-only assertion regardless of that experiment. A restricted blank-root invariant or certificate for the actual intervening route is still needed.

[H272DeepBarrier.lean](H272DeepBarrier.lean) strengthens the obstruction: for any requested rank threshold M and predecessor depth N, a nonterminating X reset image has a legal invariant-preserving predecessor path of length at least N. Write p=2^k, k=0 mod4. The prepared start (22,84p-45-6k) runs D^(k+1) to (56p-6,28p-14-3k), then X to the divergent seed (22,84p-22-3k). Rank increases by 23+3k; every transition increases rank by at most 20, so increasing k forces arbitrarily long pasts. This defeats a finite predecessor-depth existence test even with the rank and residue restrictions. It does **not** establish an authentic reset-to-reset predecessor chain or blank reachability. The main theorem `arbitrary_depth_obstruction` has only standard axioms; local blob 483a17bc2b5e208bba2995d3a50278db5e421b4b.

[H272PositiveClock.lean](H272PositiveClock.lean) proves the clock numerator of every invariant-preserving arithmetic transition is at least 6. Induction gives a lower bound of 6 times the macro count, and `unbounded_clock` proves that unbounded reachable rank forces arbitrarily large clock numerators. Exact source blob 270786e7a36a474f921972ccbe4e729a23b62c8e, checked with standard axioms only. Physical nonhalting for the prepared configurations requires the source macro simulation; this is not a blank-orbit decision.

**Next decision edge:** optimize region reuse and source-boundary intake for the intervening orbit, not further disconnected finite scans or universal rank-only barriers. Do not claim full H272 closure from this suffix. Agent33's endpoint-to-raw adapter and Agent30's Raw133 path remain the receiving interface. The earlier exact-score adapter is a distinct conditional route.
