# F344 first bridge: alignment-optimized exact arbitrary-tail witness

The previously preserved bridge-zero artifact 15303811461 (run 46244974858) gives the exact 34,674,122-step phase-0-to-phase-1 input and full endpoint on width 4096. Its original hierarchy has 184,354 nodes and a 259,877,254-byte DAG. The literal-table replay visits only addresses 1804 through 2176, ending in B at head 2176; the complete final word matches the preserved metadata. Controller-frontier macros are ineffective here (only 744 steps covered), so a different compression is useful.

**Computational advance:** crop the physical window to [1691,2202] (512 cells) and retain the exact unchanged exterior as arbitrary tails. Replaying the same trajectory with the existing hierarchical algorithm yields **30,556 nodes, 111,263 child references**, maximum single chain 8,317, and a DAG of about 8.9 MiB. The root has q/h=3/357 -> 1/485 (zero-based local head), cost 34,674,122, and exact original start/end words restricted to the window. All exterior cells are unchanged, including a nonempty left tail. The independent literal replay and original metadata match.

The tested offsets differ dramatically. Selected comparisons (base, nodes, child references, maximum single chain):
- 1691: 30,556; 111,263; 8,317.
- 1695: 27,265; 152,778; 5,545.
- 1671: 19,478; 740,754; 2,081.
- 1697: 61,584; 214,080; 16,633.
- 1737: 1,443,233; 2,188,717; 709,801.

This is not a claim of optimal alignment. Base 1691 was chosen for the low edge cost among the 45 sampled offsets. A narrower dyadic hierarchy aligned to the frequently crossed regions reduces unnecessary context dependence and repeated child scans. This is a reusable certificate optimization, not a new simulation assumption.

## Reproduction

Recover `bridge0.json` from artifact 15303811461 (or run the existing input generator). Recover `Phase0Calls.lean`, `Phase1Calls.lean`, and the common `PhasePrefixes.lean` from phase run 46250119309. In this directory:

```sh
python3 gen_cropped_bridge0.py /tmp/bridge0.json /tmp/bridge0-crop.in
g++ -std=c++20 -O3 hierarchical_replay.cpp -o /tmp/replay
/tmp/replay /tmp/bridge0-crop.dag /tmp/bridge0-crop.in
python3 gen_hier.py /tmp/bridge0-crop.dag . --tag CroppedBridge0 --chunk 64 --group 8 --max-width 512
python3 gen_cropped_bridge0.py /tmp/bridge0.json CroppedBridge0Endpoint.lean --dag /tmp/bridge0-crop.dag --prefixes PhasePrefixes.lean
```

DAG SHA256: `0c9ba79550edb8f3b86cfe2052ee9613b19515ef4227d6d8b90d1bb488fbed6e`.

The generated theorem `cropped_bridge0_good` checks the exact local root with the original `HierBlock` bank. `bridge0_entry` then instantiates that theorem with the unchanged exterior tails and checks the exact phase endpoints via `zeq_of_pad_eq`. The source generator was executed locally against the preserved original phase sources; local Lean checking is underway. Neither this computational result nor the generated source alone asserts the blank-root nonhalting theorem. The original long suffix-source run remains an independent route.

Use the compressed bridge instead of the original 4096-wide hierarchy in an alternate suffix composition with the existing four accepted phases and bridges 1/2, the compressed pump entry, and the source-accepted translated pump theorem. No source recompile of the original 260 MB bridge is necessary for that alternate.
