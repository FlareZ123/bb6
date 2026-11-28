# Raw131 — certified first-hole refinement

**Status (2026-11-28):** locally kernel-checked conditional parent theorem, not an unconditional parent Cover and not a global roster decrement. Parent is the retained Canonical38 raw131 table `1RB---1RC---0RD---0LE---------------`. All five already introduced labels are fixed and F is the only remaining fresh label; no multiplicity from fresh-label renaming.

At the authentic E0 query (4 assigned steps), nine of the 24 ordinary moves immediately enter translated cycles. Expand first holes for at most three ordinary decisions, checking translated cycles and state masks; retain all undecided cylinders. The exact tree contains 271 split nodes, 2495 translated-cycle terminals, and 3739 unresolved five-hole cylinders. Every split also accounts for the halting choice via the existing weighted first-hole theorem. The original eight-hole completion space is 25^8 = 152587890625; retained mass 3739 * 25^5 = 36513671875 (23.9296%). The complement is weighted-good at B=1000. The kernel theorem `BB6.Agent46Raw131.parent_refinement` discharges the original literal parent at arbitrary T >= 1000 **conditional on** each retained cylinder satisfying WeightedBound T. `frontier_count` and `frontier_mass` check the exact diagnostic counts. All three report only propext, Classical.choice, Quot.sound. Generic `bound_of_residuals` preserves the initial first-one row through every checked split and lifts the local audit bound to a global target without rerunning discovery.

## Reproduce

Using Lean 4.36.0-rc2 and the original semantic modules from successful artifact 15220979453 (SHA256 834d12300be226cdbcd3d47a8592d00ba973dfef4500a2b8ec2c6fc48b3d43a2), set LEAN_PATH to the extracted module directory plus the working directory. Compile the checked source with these commands from this dossier:

    g++ -std=c++17 -O3 discover.cpp -o discover
    ./discover 3 depth3.tsv
    python emit.py depth3.tsv .
    lean -o Raw131Base.olean Raw131Base.lean
    lean -o Raw131Adapter.olean Raw131Adapter.lean
    for n in $(seq -w 0 23); do lean -o Raw131Kid$n.olean Raw131Kid$n.lean || exit 1; done
    lean -o Raw131.olean Raw131.lean

depth3.tsv SHA256: 58b1f6b70358494c780bd1161a2e9b239503b282707ee93f6f84d1992efbd228. Generated modules are omitted from Git; the emitter reconstructs all 24 exactly and checks the literal parent and each child transition table. All 24 branch checks and the final theorem compiled locally. The C++ discovery is untrusted; the Lean checker validates its witnesses. A fresh CI build of the full transitive source graph and integration into the global roster are still required.

## Remaining obligations

Three 2026-10-16 archive holdouts route to this parent: F200 `1RB0LF1RC0RB0RD1LE0LE0RA1LC1LA0LD---`, F224 `1RB1RA1RC0RE0RD1LE0LE---1LF0LC0RA1LC`, F258 `1RB0RA1RC0RF0RD1LE0LE---1LF1LE1RA0LC`. These are archived IDs, not evidence of current undecidability. No dedicated source proof was found in the repository search. They remain explicit targets; do not infer that other residuals are easy. Avoid brute-force full eight-hole discovery: an initial scan exceeded 9 million nodes with many unresolved leaves. Work from the formal residual interface, stronger deciders, and exact source bridges.
