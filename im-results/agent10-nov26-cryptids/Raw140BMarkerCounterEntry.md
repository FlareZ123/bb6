# Raw140 B-marker to C-counter entry bridge

This is an intermediate, finite reachability result for the **ordinary** low frontiers in the 43/74 B-marker branch. It is deliberately stored in `im-results/`, not `results/`: it is a reusable proof bridge, not a completed nonhalting argument or an academically publishable BB(6) result.

## Exact scope

The generated Lean module `Raw140BMarkerCounterEntry.lean` starts from the exact `Raw140BMarkerCover.frontier` configurations with empty left frame and parameters `p=1, q=0, k=7`. It covers these four ordinary cases:

| Frontier parameters | Low suffix | Reachability cost | C-counter entry |
|---|---:|---:|---|
| `n=0, s=s6421` | `42` | 2,815 | `counterCfg 8 0 (3^19 2) c32` |
| `n=0, s=s6405` | `42` | 2,815 | `counterCfg 8 0 (3^19 2) c32` |
| `n=1, s=s64` | `215` | 3,535 | `counterCfg 8 0 (3^23 2) c32` |
| `n=1, s=s6221` | `42` | 2,983 | `counterCfg 8 0 (3^21 2) c32` |

The raw routes are block-exit certificates replayed by Lean using `stepR`, `stepL`, `sweepR`, `sweepL`, and `join`. The reported costs are primitive machine steps, not block exits.

## Continuation through the existing C-counter

The module also composes the existing `Raw14042Counter.counterIter` and `Raw14042CGeneral.depleteC` lemmas. The resulting BL boundary states are:

| Source frontier | After `counterIter` | After `depleteC` |
|---|---|---|
| `s6421` or `s6405` | `counterCfg 27 3 [2] c315` | `BL([], 2^31 ++ T(3) ++ 325)` |
| `s64` | `counterCfg 31 4 [2] c31` | `BL([], 2^35 ++ T(4) ++ 32)` |
| `s6221` | `counterCfg 29 3 [2] c3242` | `BL([], 2^33 ++ T(3) ++ 35221)` |

These are concrete entry/exit states in the already-developed counter network. In particular, the low frontier does not merely reach a prep-shaped configuration: it reaches the C-counter, consumes its entire leading 3-bank, and reaches the next BL boundary.

## Limitations and next mathematical obligation

- This certificate is for the stated fixed parameters and **empty** frame. It does not establish the same transition for arbitrary `p,q,k` or a nonempty frame.
- It covers four of the ordinary low suffixes, not all twelve frontier cases and not the exceptional frontier.
- The C-counter iteration and `depleteC` transition are formalized, but the subsequent odd-parity outer return from these BL states is still an open obligation. Therefore this is **not** a nonhalting proof for M43/M74 and does not close their `Cover` leaves.
- The high-phase `high43_post`/`high74_post` theorems can specialize to these frontiers when their residual parameters are exactly `(1,0,7,n,s)`; the blank-start connection to those B-seed states remains a separate obligation.

## Reproduction

From the repository root, in the pinned Lean environment:

```bash
python im-results/agent10-nov26-cryptids/generate_raw140_marker_low.py > im-results/agent10-nov26-cryptids/Raw140BMarkerLow.lean
python im-results/agent10-nov26-cryptids/generate_raw140_marker_exception.py > im-results/agent10-nov26-cryptids/Raw140BMarkerExceptional.lean
python im-results/agent10-nov26-cryptids/generate_raw140_bmarker_counter_entry.py > im-results/agent10-nov26-cryptids/Raw140BMarkerCounterEntry.lean
```

The generated source is a certificate, not trusted generator output: the workflow compiles the module and audits the axioms of the raw routes and the four end-to-end frontier-to-BL theorems.
