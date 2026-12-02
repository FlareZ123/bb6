# H272: compressed forward reachability and canonical reset ancestry

**Status (2026-12-02):** unconditional source-level weighted Cover at B>=2^280 established by a two-sided rank cut, without deciding authentic halting or replaying the middle orbit. See the [mathematical result](../../results/2026-12-02-h272-two-sided-rank-cut-agent30.md) and [accepted 28-shard final join](https://github.com/FlareZ123/bb6/actions/runs/46978723143). The earlier prefix, terminal stretch, and basin certificates below are historical development; the forward reachability gap is not needed for this upper bound.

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
The theorem uses kernel reduction, not native_decide.

## Reset-interval continuation (2026-11-30)

**New checked endpoint:** the rank-coordinate theorem `H272Reset1000.checkedPath` connects (a,b)=(6,6440847205) to (6,19574889177). Rank S=a+b moves from 6440847211 to 19574889183. All 38 generated modules (27 independent-sized table files, 10 route files and final theorem) compiled locally with Lean 4.36.0-rc2 using `decide +kernel`, no native_decide; final axioms propext, Quot.sound. The generator accounts for 3,772,510,412 macro applications, but the theorem establishes reachability, **not** the exact count. This is a continuation of the already checked initial prefix. The remaining middle gap is from (6,19574889177) to (22,2166395068749415480946728222).

The new rank coordinate makes every source letter triangular affine: (S,b)↦(S+d,xS+yb+c). [H272Region](H272Region.lean), [Blocks](H272RegionBlocks.lean), [Loop](H272RegionLoop.lean) and [DAG](H272RegionDAG.lean) certify exact integer guard transport, composition, repetitions and backward-referenced table reuse. The DAG checker is a valid generic calculus, but evaluating a large table in one kernel reduction was too expensive; separate proofs or the specialized reset summary calculus are preferable.

[H272ResetLine](H272ResetLine.lean) checks a source word across an affine rank line modulo four using two endpoints, including closed-form D runs. [H272ResetSweep](H272ResetSweep.lean) certifies an entire reset interval once, not once per starting rank. [H272ResetPhase](H272ResetPhase.lean) combines a list of sound sweep summaries, checks interval containment, and applies an arbitrary number of identical rank-stride repeats. [generate_reset.py](generate_reset.py) is an untrusted exact-integer interval discovery generator; cache entries never replace proof checks. Pilot: 1000 blocks use 2677 distinct sweeps, 8048 cache hits; discovery took 0.57 s, compared with 3.69 s in the earlier two-dimensional region prototype (different phase segmentation; not an exact equal-work speedup). A 100-block direct certificate reached (22,19327408686) before the larger continuation.

Reproduce in a directory containing these sources and Agent33's pinned H272RankBound.lean (Git blob ba71724d6e63ca30445bfa9d67c80d462f68b3ee):

```sh
export LEAN_PATH=.
for f in H272RankBound H272Region H272RegionBlocks H272RegionLoop H272ResetLine H272ResetSweep H272ResetPhase; do
  lean -o "$f.olean" "$f.lean" || exit 1
done
python3 generate_reset.py 6 6440847205 68719476736 1000 H272Reset1000 . --compact --shard 100 --batch 100
while read -r hash file; do test "$(git hash-object "$file")" = "$hash" || exit 1; done < reset-middle.blob-hashes
for i in $(seq 0 26); do f=H272Reset1000Table$i; lean -o "$f.olean" "$f.lean" || exit 1; done
for i in $(seq 0 9); do f=H272Reset1000Part$i; lean -o "$f.olean" "$f.lean" || exit 1; done
lean H272Reset1000.lean
```

The 38 exact checked source hashes are in [reset-middle.blob-hashes](reset-middle.blob-hashes); bulky generated sources are regenerated. All theorem inputs use the exact pinned arithmetic aStep. No source-level external machine theorem is claimed here.

## Backward coalescence basin

Instead of requiring the earlier forward certificate to land at the exact previously checked terminal-stretch start, use a large *set* of sufficient reset states. Write (T=2166395068749415480946728244), the rank of the checked merged state, and (n=(T-S)/4) for an a=22 reset of rank S congruent to T modulo 4. A fixed reset-to-reset word on an interval of deficit indices [l,h] has rank increment 4d>0, so its deficit map is n↦n−d. Repetition exits the interval through e=l−d+((n−l) mod d). Consequently membership in the positive basin of T can be propagated from the earlier exit window [l−d,l) by periodic masks, without enumerating each start. The computation deliberately treats unsuccessful or unavailable paths as **unknown**, not certified nonmembers.

[backward_basin.cjs](backward_basin.cjs) discovers exact integer affine guards and computes those masks; [H272BackwardBasin.lean](H272BackwardBasin.lean) proves `row_good` (an entire row follows from the checked word and its exit window), `repeated_exit` (a checked repeated transition to a certified point), and interval joins. The generic module passed the existing manual source-closure audit [46918915966](https://github.com/FlareZ123/bb6/actions/runs/46918915966) at 0c060589a30388292321aa15d521270e908d66ea. It uses only approved standard Lean axioms.

The exact-integer experiment with 100,000 rows covers 1,994,660,940 deficit indices (plus zero), including 1,990,410,717 positive indices; every index from 7,452,541 through 1,994,660,940 is computationally positive. This is **not yet a checked universal band**. The previously checked suffix from T is reused, not recomputed. The largest discovered positive single row spans 939,524,096 indices. A smaller 58,720,256-index row, n=27,035,532 through 85,755,787 inclusive (rank width 234,881,024), has a certificate with 1,067 distinct word summaries and 4,440 shared exit point nodes, 57 Lean modules, generated by [generate_basin_proof.cjs](generate_basin_proof.cjs) and committed as [basin58m](basin58m/manifest.json) at d64708525bf668234dfa117889708a61242c43eb. Its theorem `H272Basin58M.certified_band` passed the full source-closure audit [46919426406](https://github.com/FlareZ123/bb6/actions/runs/46919426406). Every selected word is checked by sweep_sound, every repeated edge by reset_use_sound, and the final universally quantified band by row_good. No trust in the JS masks or external exact-count orbit is required by the accepted proof.

Reproduce discovery and candidate proof:

```sh
node backward_basin.cjs 2166395068749415480946728244 10000000000 100000
node generate_basin_proof.cjs basin58m 5965 8000 2166395068749415480946728244 H272Basin58M
```

The accepted [H272BasinSource](H272BasinSource.lean), audit [46922058274](https://github.com/FlareZ123/bb6/actions/runs/46922058274), proves a common receiving interval for **both** canonical reset types. Set L=2166395068749415480603705096 and H=2166395068749415480838586116. For a=22 and S≡0 (mod 4), every rank in [L,H] reaches T. A=6, S≡3 (mod 4) has a checked D^87 X sweep with rank stride 281 across [L−281,H−281]. Consequently either type in the common interval [L,H−281] reaches the terminal state. The actual theorem `H272BasinSource.cover_of_entry` derives `Cover (WeightedBound B) (forgetHaltRows H272EndpointCover.h272)` for B≥2^280 from just a blank-root Reach into this common canonical interval. It does not show the authentic blank orbit enters that interval, nor resolve the explicit divergent prepared reset families at other ranks. Do not extrapolate local merging to a global rank-only termination theorem. All accepted modules use only standard Lean axioms, no native axioms or sorry.

## New canonical reset-to-reset ancestry obstruction

The previous deep-barrier theorem allowed long prepared nonreset pasts. The new [H272CanonicalAncestry](H272CanonicalAncestry.lean), [H272CanonicalPredecessor](H272CanonicalPredecessor.lean), and [H272CanonicalFamily](H272CanonicalFamily.lean) establish **three consecutive genuine canonical X reset-to-reset ancestors**, uniformly at arbitrarily high rank, of a divergent seed from the prior barrier family.

Let S=a+b, e=3b−S. On the low-side section S≡3, b≡1 (mod 4), UDVD sends (S,e) to (S+24,16e−360) under S≥100, e≤24, S+16e≥339. Thus e after j cycles is 24+16^j(e−24). The exit UDVX is valid when S+4e≥69 and S+16e≤333 (with the same section, S≥100 and e≤24); it resets to a=22 at rank S+41.

Write T=84·2^k−3k, d=3k+44+24j. For k≡0 (mod 4), 2^k≥4, δ≥0 divisible by four and q=δ+d, the exact path D^(k+1) (UDVD)^j UDVX connects reset rank T−q to T−δ provided

* q≤28·2^k+8;
* 8q·16^j≤T−δ−14;
* T−δ+10≤32q·16^j.

Take h≥0, F=16^h, k=80F, j=20F−h−2, d=720F−24h−4. Then 2^k=256F·16^j, and all conditions hold for q=td, δ=(t−1)d, t=1,2,3. Consequently the four reset ranks T−3d,T−2d,T−d,T are distinct, positive at arbitrary high scale and all divisible by four, so each has a=22,b≡2 (mod 4). The final T is exactly the earlier divergent seed's rank. These are actual arithmetic paths, not merely residue matches. This is a uniform infinite family, not finite extrapolation. It excludes canonical predecessor-depth tests of depth up to three as sufficient conditions for global termination; it does **not** establish arbitrary reset-depth obstruction or genuine blank ancestry.

Compile these three modules after H272ResetSweep.lean. All the printed axioms of the new theorems are standard (propext, Classical.choice, Quot.sound), including `family_arbitrarily_high`. Source hashes: H272CanonicalAncestry aafe151317b79e89a56169e315ce356df46c604d, H272CanonicalPredecessor 3e2f0d575fb3d064d2dd24eb325268c49fb7d9e5, H272CanonicalFamily 749138167620ca7e23c2773d0b56b955683122b5.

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

**Next decision edge:** exploit interval reuse and the actual long repeated reset phases to bridge the intervening orbit; a root-restricted invariant must distinguish the explicit divergent canonical ancestors. Do not rely on universal rank/residue or shallow predecessor tests. Do not claim full H272 closure from this suffix. Agent33's endpoint-to-raw adapter and Agent30's Raw133 path remain the receiving interface. The earlier exact-score adapter is a distinct conditional route.

## Parameterized continuation and compact proof DAG (2026-12-02)

The reset-word calculus can be generalized to an affine prepath. Write its state at offset y as (S+y,b+g*y), where the reset-root rank is B=S-c. A continuation summary consists of the root type z, fixed prefix cost c, residue pair, exact linear guard region in (S,b,g), a rank jump, a maximum prepath offset, and an optional opposite-reset detour window. The same continuation can be reused at another rank whenever these conditions hold. [H272Continuation](H272Continuation.lean) proves this rule, including rebase, child, repeated terminal and alternate-reset actions (audit [46923773392](https://github.com/FlareZ123/bb6/actions/runs/46923773392)).

[H272Guard3](H272Guard3.lean) proves exact rectangular normalized guard implication and affine image/shift transport (audit [46924004327](https://github.com/FlareZ123/bb6/actions/runs/46924004327)), and direct half-plane domination using a cross-multiplied rank/slope residual (audit [46925271283](https://github.com/FlareZ123/bb6/actions/runs/46925271283)). [H272ContApply](H272ContApply.lean) checks each child and terminal action directly against its parent region at its specified offset. No inferred guard, cache hit or word is trusted.

The 99-node [first pilot](contpilot100/H272ContPilot100.lean), audit [46924952125](https://github.com/FlareZ123/bb6/actions/runs/46924952125), checks a new source-arithmetic path from reset type 6 at rank 19574889183 to rank 19574910079. The latter is reachable from the authentic root by composing with the previously checked middle prefix. This is a real checked continuation but a small fraction of the full gap.

[H272ContDAG](H272ContDAG.lean) is a reflected, backward-indexed checker designed to avoid a tactic proof per node. Its producer [generate_cont_data.cjs](generate_cont_data.cjs) writes only node metadata and backward references, with a kernel-decidable check per shard. The candidate [1604-node DAG](contdata1604/H272ContData1604.lean) (commit d70fa0e418578f6bc01aed248f9c75c55b244761) covers rank 19574889183 -> 20043180611, 140 reused child references, 1743 child edges and 1,943,994 terminal rounds reported by discovery. Its source-closure run [46926256283](https://github.com/FlareZ123/bb6/actions/runs/46926256283) is pending at this checkpoint; the exact candidate endpoint is not yet a checked result. Earlier two DAG checker audits failed at elaboration (reserved identifier and inferred binder type), not mathematical counterexamples. The prior 99-node proof does not depend on the reflected DAG.

### Discovery performance and next direction

The untrusted [recursive_blocks.cjs](recursive_blocks.cjs) exact-integer search with wider guard boxes plus cross-multiplied domination improves reuse; all timings are approximate JS runtime, not comparable to native upstream throughput. At the prefix endpoint, 10,000-node tests yielded 49 hits and rank 24076896931 (narrow), versus 239 hits and rank 26724240972 (wide). The single-root 1604-node proof candidate is generated by:

```sh
node generate_cont_data.cjs contdata1604 3000 H272ContData1604
```
(CLI default shard size 70 reproduces the committed partition.)

Four independent, exact-arithmetic single-root discovery trials at published segment starts, each capped at 10,000 attempted nodes and 12 children per node, used wide boxes. The claimed rank advances below are unverified until a certificate is generated and checked; no direct BB(6) consequence follows from benchmarks.

| Reset | Start rank | Predicted advance | Cache hits | Unique records |
|---|---:|---:|---:|---:|
| 6 | 5188147064325454371 | 11041230312 | 744 | 9998 |
| 6 | 87383919437046670870276383 | 159578265602508 | 1758 | 9999 |
| 22 | 2166359397945410667540820416 | 21520492925752011816 | 485 | 9999 |
| 22 | 2166392322267356421105059804 | 328388646571700 | 489 | 9998 |

The last segment remains difficult: a naive extrapolation is not a feasible full certificate. The scale dependence is highly nonuniform; a universal rank-bound shortcut is disproved above. Prioritize a stronger reusable region/cycle representation or a mathematically sound way of importing the upstream closed Rocq theorem, not another blind full replay. The backward basin already eliminates the need to hit a single terminal cut point; another larger basin alone does not close the forward gap.

A final generalization [H272ContRepeat](H272ContRepeat.lean) (6a3eebbbea840e97f50febf141b7e70ba365d143) proves arbitrary repetition of an entire certified continuation with only two endpoint region checks and a detour/prefix bound. Source run [46927270706](https://github.com/FlareZ123/bb6/actions/runs/46927270706) passed the full source-closure audit. Add repeat-child actions to the reflected checker and generator. With guard slope along each shift known exactly, maximal repetitions follow by integer division, avoiding one child edge per repeated block.
