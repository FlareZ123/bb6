# Raw140 B-marker: finite high/low frontier

**Status:** intermediate result in `im-results/`; this is not a nonhalting proof and does not determine BB(6). The Lean statements below are the intended proof interface. The initial source gate was dispatched as run `46221937264`; that run checks the earlier low-frontier version. The later exceptional-post extension still needs its own CI source check.

## The reduction

The existing `Raw140BMarker.high43` and `high74` theorems drain the high B-counter. Their residual output has the form

```lean
K (1 + 6 * rounds n s) (3 * rounds n s)
  (p - 3 * rounds n s) n' s' X
```

with `n' < 2` and the exact balance
`6*n' + rank s' = 6*n + rank s - 11*rounds n s`.

This contribution closes all twelve possible low residual tails when the remaining 5-bank has size at least seven. The generator `generate_raw140_marker_low.py` emits twelve explicit Lean block-run certificates; each route is checked against `base`, not trusted from the Python simulator.

| Residual `(n,s)` | consumed 5s `j` | added exponents `(a,b)` | output suffix |
|---|---:|---:|---|
| `(0,s62)` | 2 | (3,0) | 215 |
| `(0,s64)` | 3 | (4,2) | 42 |
| `(0,s6221)` | 2 | (3,0) | 2222 |
| `(0,s6421)` | 4 | (5,4) | 42 |
| `(0,s6405)` | 4 | (5,4) | 42 |
| `(0,s62542)` | 4 | exceptional | marked C-counter |
| `(1,s62)` | 4 | exceptional | marked C-counter |
| `(1,s64)` | 4 | (5,4) | 215 |
| `(1,s6221)` | 4 | (5,6) | 42 |
| `(1,s6421)` | 6 | (7,6) | 215 |
| `(1,s6405)` | 6 | (7,6) | 215 |
| `(1,s62542)` | 5 | (6,6) | 215 |

Here `p` in `K` is the outer bank parameter; the low-route generator is called with `p-1`, because `K` starts with `U 3 (p+1)`. The ordinary exits first reach an EL configuration with right word
`U 1 (q+a) ++ [5] ++ U 1 (p-1+b) ++ [5] ++ T`.
`Raw140DoubleOnes.collect` consumes the leading spare 5 and yields the ER double-ones bank

```lean
boundary 4 true
  (1 :: 1 :: (U 3 (p-1+b) ++ 1 :: (U 3 (q+a) ++ U 5 (k-j-1) ++ X)))
  T
```

The two exceptional routes instead reach the BL marked C-counter
`23 2^7 31`.

The existing `Raw140DoubleOnes.drain` is a promising next tool for the ordinary
cases, but it is **not directly applicable yet**: its suffix automaton expects
`trip115 n ++ tailWord s`, where `Raw140ERSuffix.Tail` has words
`542, 152, 1121, 5215, 1155, 11511`. The new low exits end in `215`, `42`,
or `2222`. A separate, kernel-checked suffix transduction is needed before
using `drain`; do not silently identify these alphabets.

## Exceptional normalization

`generate_raw140_marker_exception.py` generates a fixed, frame-preserving 143-step proof:

```lean
boundary 1 false (3 :: X) (2 :: 3 :: 2^7 ++ 3 :: 1)
  --> boundary 4 true (2 :: 6^7 ++ 7 :: X) (3 :: 3 :: 1)
```

The shared `Raw14042CounterLocal.prep31` theorem then gives

```lean
boundary 1 false (6^7 ++ 7 :: X) (2 :: 2 :: 3 :: 2)
```

The new `Raw140BMarkerCover.exceptionalPost` and `lowPost` compose this with the low routes. Consequently `high43_post` and `high74_post` target a normalized frontier: ten ER double-ones cases and two BL 6-bank cases.

## Files and verification

- `Raw140BMarkerCover.lean`: low-route table, `lowRaw`, `low`, `high43_frontier`, `high74_frontier`, and the exceptional normalization / `high*_post` statements.
- `generate_raw140_marker_low.py`: exact twelve-route generator; imports the symbolic run helpers and emits Lean transition certificates.
- `generate_raw140_marker_exception.py`: exact 143-step C-counter-to-prep31 generator.
- `.github/workflows/agent10-nov26-weighted-leaves.yml`: the `raw140-three-hole-all` target source-compiles the cover and audits route / composition theorem axioms. It pins the Raw140 `BlockFAR` source to `im-results/agent13-block-far/BlockFAR.lean` to avoid the repository's duplicate module name.

The run `46221937264` failed before reaching the B-marker step: the preceding `Raw140ThreeHoleCut` closure found the repository's duplicate `BlockFAR` module. The workflow now pins that closure as well as the B-marker closure to `im-results/agent13-block-far/BlockFAR.lean`. Run `46222680847` was dispatched on the code containing the exceptional extension, but its source gate is still in progress; treat `exceptionalPost`, `lowPost`, and `high*_post` as pending until its result is inspected.

## Prep-frame probe (simulation only)

A separate block-simulator probe appended a nonempty right frame `Y` to each of
the six `Raw14042CounterLocal` prep inputs. For sample frames
`Y = 5215, 42, 2222`, the transitions for `prep31`, `prep315`, and
`prep35221` preserve the appended `Y`; `prep32`, `prep325`, and
`prep3242` read into it and are not directly frame-generalizable by the same
argument. This suggests first deriving right-frame versions of the three
preserving prep lemmas by replaying their step proofs with a symbolic suffix.
For `p=1,q=0,k=7`, M43 block simulation gives the following first
prep-shaped hits (all empirical; block exits / M43 primitive cost). M74 had
the same block-exit counts in these samples, with small primitive-cost
differences in some cases (e.g. +2 for routes 62 and 64):

| Route | First hit | Block exits / cost | Right word at hit |
|---|---|---:|---|
| `6221` | `prep32` prefix | 163 / 535 | `332215` |
| `6421`, `6405` | exact `prep31` | 879 / 2719 | `331` |
| `64464` | exact `prep31` | 1111 / 3439 | `331` |
| `6446221` | exact `prep31` | 927 / 2887 | `331` |
| `62` | `prep32` prefix | 8153 / 26861 (M43) | `3325215` |
| `64` | `prep32` prefix | 8099 / 26661 (M43) | `3325215` |
| `6446421`, `6446405` | `prep32` prefix | 9937 / 32775 (M43) | `332115152` |
| `64462542` | no hit found | 50,000-block search | — |

The exact `prep31` hits can use a right-frame generalization of the existing
theorem (though the first hits above have empty suffix).

Do not extrapolate the sample `k=7` paths uniformly in the 5-bank size. For
route `6421` at `r=0`, the simulator finds exact `prep31` at `k=7`
(879 blocks / 2719 steps) and `k=8` (944 / 2924), finds no exact `prep31`
within 20,000 blocks at `k=9`, and finds one at `k=10` (7401 / 21789).
The route-to-prep behavior is therefore parameter-sensitive; a uniform
symbolic bridge must account for the remaining 5-bank, not just the low-tail
label. The `prep32` hits
carry nonempty suffixes and cannot use the exact theorem without a stronger
framed/extended transition. These data prioritize the ordinary cases but do
not establish any infinite run.


## New frame-preserving continuation into BGeneral (certificate added; CI pending)

A separate generated Lean certificate now covers the four ordinary residual frontiers
`(n,s)=(0,s6421),(0,s6405),(1,s64),(1,s6221)` at `p=1,q=0,k=7`.
Unlike the older first-hit `prep31` table above, this route stops before reading
the left frame and therefore works for arbitrary `X`:

| Residual | Primitive steps | Right word at `boundary 4 false X` |
|---|---:|---|
| `s6421`, `s6405` | 695 | `1^8 5 1^4 5 2 1 5` |
| `s64` | 797 | `1^8 5 1^6 5^2 4 2` |
| `s6221` | 789 | `1^8 5 1^6 5 2 1 5` |

More importantly, each frame theorem composes with
`Raw14042BGeneral.exitFront`: if the left frame is
`U 3 (j+1) ++ AB (n+1) ++ X'`, the frontier reaches
`boundary 4 true (3::3::3::X')` with right side
`1 ++ TA n ++ U 1 j ++ Y`, where `Y` is the corresponding word in the table.
This is a parameterized bridge into the existing BGeneral bank machinery and
does not require an empty frame.

For the special case `X=[]`, a second finite certificate continues through the
C-counter: `s6421/s6405` reach `counterCfg 8 0 (3^19 2) c32`,
`s64` reaches `counterCfg 8 0 (3^23 2) c32`, and `s6221` reaches
`counterCfg 8 0 (3^21 2) c32`. Applying the existing `counterIter` and
`depleteC` theorems reaches the next BL boundaries. This empty-frame
continuation is distinct from the arbitrary-frame BGeneral bridge.

The high-phase composition module `Raw140BMarkerHighComposition.lean`
now specializes both `high43_post` and `high74_post` to these four zero-drain
cases. It proves that each of the eight sibling/case seeds reaches the
corresponding normalized frontier for arbitrary `X`; it also composes with
BGeneral for frames of the form `U3(j+1) ++ AB(n+1) ++ X`, and with the
C-counter/depletion path when `X=[]`. Thus the new certificates connect the
high and low phases for these four residuals, rather than merely proving an
isolated low-route simulation.

The source and generator are `Raw140BMarkerCounterEntry.lean`,
`generate_raw140_bmarker_counter_entry.py`, `Raw140BMarkerHighComposition.lean`,
and `Raw140BMarkerCounterEntry.md`. The workflow now compiles both modules and
audits the frame, BGeneral, high-phase, and C-counter composition theorems.
Treat the mathematical claims as certificate candidates until that source gate
completes; the prior empirical first-hit table remains a separate experiment.


## Highest-value next work

1. Run the current `raw140-three-hole-all` source gate and fix any Lean elaboration or dependency-resolution failures.
2. Connect the actual blank-start trajectory to one of the eight now-formalized high B seeds. Then prove that its residual frame has the required `U3(j+1) ++ AB(n+1) ++ X` shape (or is empty) and close the BGeneral/BL outer return. Do not repeat the low-route derivation.
3. Investigate the normalized BL 6-bank frontier against the `prep31/prep32/prep315/prep325` suffix transducer in `Raw14042CounterLocal`. For the exceptional post-frontier with `j=0,1,2` and `k=7`, the block simulator finds an exact right suffix `332` after 70 block exits (194 primitive steps), so the existing `prep32` theorem applies at that sample point. The corresponding left outputs are `2 6^8 5 3^3 5^4` for `j=0`, and `2 6^8 7 3^(6j-1) 1 3^(3j+3) 5^4` for `j=1,2`. This 70-step parameterized bridge is not yet Lean-generated or proved.

For `j=1,2`, continuing the same simulation from the exceptional post-frontier
finds the exact prep-state sequence
`prep32 -> prep315 -> prep325 -> prep3242 -> prep35221 -> prep31 -> prep32`.
The first occurrences are at block exits
`70, 174, 278, 400, 534, 683, 843` (primitive costs
`194, 486, 778, 1116, 1490, 1903, 2349`). The left 6-run grows by one at
successive prep states while the leading 3-run is consumed; after the
`prep35221 -> prep31` transition, an additional `2 6^2` marker appears.
This looks like a finite-state counter transducer, but the bridges between
prep inputs have not been Lean-proved.

The existing `Raw14042CounterLocal` prep lemmas map these exact inputs to
the next BL suffixes:
`prep31 -> 2232`, `prep32 -> 22315`, `prep315 -> 22325`,
`prep325 -> 223242`, `prep3242 -> 2235221`, and
`prep35221 -> 2232231`. The formal target is to prove the six intervening
BL-to-prep bridges with symbolic left/right frames, then identify whether the
resulting counter invariant reaches the existing `twoPump` / `boundaryOne`
lemmas. Ordinary low-frontier simulations also encounter prep-shaped prefixes, but with extra right suffix, so they are not direct inputs to the exact prep lemmas. Treat all of these observations as empirical, not as a proof of a cycle.
4. Keep the finite-frontier theorem separate from any claim of nonhalting. A genuine BB(6) upper bound still requires closing every reachable frontier and all other machine families.
