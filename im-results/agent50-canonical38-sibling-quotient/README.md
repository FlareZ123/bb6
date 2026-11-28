# Canonical38 root-sibling FAR6 search

This is a candidate-discovery experiment on the **61 quotient-canonical open children** from the seven exact Canonical38 root-sibling parents. It uses the existing Agent19 farbank.cpp finite-automaton certificate search through six states.

## Reproduction

Run from the repository root:

    bash im-results/agent50-canonical38-sibling-quotient/run_far6.sh [output-directory]

The input builder reads the committed canonical-124.json and root-sibling-first-hole-sweep.json, selects parent residual indices 0, 2, 4, 6, 8, 9, 10, and applies the same state-introduction cut used by the Lean quotient refinement. It asserts exactly 61 unique canonical child tables before invoking FAR6.

The FAR bank output is **untrusted candidate evidence**, not a theorem. Any hit must be translated into a Lean-checkable certificate and independently verified before it can close a residual. A zero-hit result excludes only this finite-automaton family through six states.

All generated input, output, and logs belong in im-results/; this search alone does not establish a BB(6) upper bound or change the exact residual count.
