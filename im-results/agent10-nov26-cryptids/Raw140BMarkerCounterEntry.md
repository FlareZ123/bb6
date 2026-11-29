# Raw140 B-marker to C-counter entry bridge

This is an intermediate, finite reachability result for the **ordinary** low frontiers in the 43/74 B-marker branch. It is deliberately stored in `im-results/`, not `results/`: it is a reusable proof bridge, not a completed nonhalting argument or an academically publishable BB(6) result.

## Exact scope

The generated Lean module `Raw140BMarkerCounterEntry.lean` covers four ordinary `Raw140BMarkerCover.frontier` cases at `p=1, q=0, k=7`. It first proves a frame-preserving prefix for arbitrary left frame `X`, then (only when `X=[]`) continues into the C-counter and its next BL boundary.

| Frontier parameters | Low suffix | Reachability cost | C-counter entry |
|---|---:|---:|---|
| `n=0, s=s6421` | `42` | 2,815 | `counterCfg 8 0 (3^19 2) c32` |
| `n=0, s=s6405` | `42` | 2,815 | `counterCfg 8 0 (3^19 2) c32` |
| `n=1, s=s64` | `215` | 3,535 | `counterCfg 8 0 (3^23 2) c32` |
| `n=1, s=s6221` | `42` | 2,983 | `counterCfg 8 0 (3^21 2) c32` |

The raw routes are block-exit certificates replayed by Lean using `stepR`, `stepL`, `sweepR`, `sweepL`, and `join`. The reported costs are primitive machine steps, not block exits.

### Frame-preserving prefix for arbitrary X

For all four cases, the proof stops exactly before reading the first symbol of the left frame. The resulting boundary is `boundary 4 false X ...`:

| Frontier | Prefix cost | Right word at the frame boundary |
|---|---:|---|
| `(n=0,s6421)` and `(n=0,s6405)` | 695 | `1^8 5 1^4 5 2 1 5` |
| `(n=1,s64)` | 797 | `1^8 5 1^6 5^2 4 2` |
| `(n=1,s6221)` | 789 | `1^8 5 1^6 5 2 1 5` |

This prefix theorem is valid for every `X : List Sym`; it is the general frontier reduction. The next transition would inspect the head of `X`, so the continuation into the C-counter below is currently specialized to the blank frame `X=[]`.

### Composition with the existing BGeneral exit

The frame-preserving boundary also composes with `Raw14042BGeneral.exitFront`. For any `j,n` and suffix `X`, when the left frame has the form

```
U 3 (j+1) ++ AB (n+1) ++ X
```

the four frontiers reach the BGeneral output boundary `boundary 4 true (3::3::3::X) ...`. The right tail is prepended by `1 ++ TA n ++ U 1 j`, followed by the explicit frontier-specific word from the table above. The Lean module contains all four parameterized compositions.

This is the more reusable continuation: it turns the low B-marker frontier into an input accepted by the existing BGeneral bank machinery without assuming that the left frame is empty. The remaining task is to show that the actual blank-start/root frame has the required `U3 ++ AB ++ X` shape and then close the resulting BGeneral outer return.



## Continuation through the existing C-counter

The module also composes the existing `Raw14042Counter.counterIter` and `Raw14042CGeneral.depleteC` lemmas. The resulting BL boundary states are:

| Source frontier | After `counterIter` | After `depleteC` |
|---|---|---|
| `s6421` or `s6405` | `counterCfg 27 3 [2] c315` | `BL([], 2^31 ++ T(3) ++ 325)` |
| `s64` | `counterCfg 31 4 [2] c31` | `BL([], 2^35 ++ T(4) ++ 32)` |
| `s6221` | `counterCfg 29 3 [2] c3242` | `BL([], 2^33 ++ T(3) ++ 35221)` |

These are concrete entry/exit states in the already-developed counter network. In particular, the low frontier does not merely reach a prep-shaped configuration: it reaches the C-counter, consumes its entire leading 3-bank, and reaches the next BL boundary.


## High-phase composition for both siblings

`Raw140BMarkerHighComposition.lean` specializes the existing `high43_post` and
`high74_post` theorems to the four zero-drain cases above. Thus, for each
sibling, the exact seeds

- `boundary 1 true (U 5 7) (counter 1 s6421)`,
- `boundary 1 true (U 5 7) (counter 1 s6405)`,
- `boundary 1 true (U 5 7) (counter 2 s64)`, and
- `boundary 1 true (U 5 7) (counter 2 s6221)`

reach their corresponding normalized low frontiers for arbitrary left frame
`X`. The module then composes these high-phase results with the BGeneral exit
for frames of the form `U3(j+1) ++ AB(m+1) ++ X`. In the empty-frame
specialization, both M43 and M74 reach the explicit BL states in the preceding
table after the C-counter iteration and depletion.

This is a genuine high-to-low composition for eight sibling/case combinations,
but it is not yet a BB(6) root proof: the actual blank-start connection to these
seeds and the final continuation from the BGeneral/BL boundaries remain open.

## Limitations and next mathematical obligation

- The frame-preserving prefix and BGeneral composition are valid for arbitrary suffixes of the stated form. The C-counter continuation and BL depletion are currently proved only for the stated fixed parameters with **empty** frame. None of these results establishes the same transition for arbitrary `p,q,k`.
- It covers four of the ordinary low suffixes, not all twelve frontier cases and not the exceptional frontier.
- The C-counter iteration and `depleteC` transition are formalized, but the subsequent odd-parity outer return from these BL states is still an open obligation. Therefore this is **not** a nonhalting proof for M43/M74 and does not close their `Cover` leaves.
- The high-phase specializations are now formalized for the four zero-drain residuals in both M43 and M74. The remaining root obligation is to connect the blank tape to these exact B-seed states and to close the BGeneral/BL continuation.

## Reproduction

From the repository root, in the pinned Lean environment:

```bash
python im-results/agent10-nov26-cryptids/generate_raw140_marker_low.py > im-results/agent10-nov26-cryptids/Raw140BMarkerLow.lean
python im-results/agent10-nov26-cryptids/generate_raw140_marker_exception.py > im-results/agent10-nov26-cryptids/Raw140BMarkerExceptional.lean
python im-results/agent10-nov26-cryptids/generate_raw140_bmarker_counter_entry.py > im-results/agent10-nov26-cryptids/Raw140BMarkerCounterEntry.lean
```

The generated source is a certificate, not trusted generator output: the workflow compiles the module and audits the axioms of the raw routes and the four end-to-end frontier-to-BL theorems.
