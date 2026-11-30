# Exact Raw131 parent graft, 40 additional cylinders

Kernel checked in Lean 4.36.0-rc2 against original semantic artifact 15220979453. Original depth-three trace SHA256 58b1f6b70358494c780bd1161a2e9b239503b282707ee93f6f84d1992efbd228. All 15 original FAR certificates and original parent rebuilt. Each literal bound is inserted once as a .bounded node; the source checker verifies table equality and the bound.

Generated Raw131Graft.lean proves BB6.Agent28Raw131Graft.parent_refinement (T >= 1000, assuming bounds on remaining frontier), frontier_count = 3684 and frontier_mass = 35976562500. Standard axioms only. Exactly 40 five-hole cylinders and 390625000 normalized completions are removed; earlier nine independent bounds are not included.

Reproduce: original im-results/agent46-raw131/discover.cpp with argument 3. Generate and compile forty bound modules from graft40.tsv as in NEW-CUTS.md. Run python graft_parent.py ORIGINAL_DIR depth3.tsv OUTPUT_DIR graft40.tsv. Compile 24 Raw131GraftKidNN modules then Raw131Graft with original Raw131Base, Raw131FAR, Raw131Adapter and bound modules on LEAN_PATH. Generator untrusted; Lean checks source cut, count and mass. Direct list-filter count exceeded memory. No unconditional parent closure or Canonical37 decrement claimed.
