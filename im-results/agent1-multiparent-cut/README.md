# Parameterized first-hole cut engine: Raw15, Raw19, and Raw26

This pilot reuses the exact persistent side scanner from Agent32's Raw30 work and the generic Agent46CanonicalCut.bound_of_residuals proof adapter. It does not introduce a new proof calculus or a new workflow. The C++ generator is untrusted discovery; every split, cycle, state-mask closure, residual count, and weighted completion mass is rechecked by Lean 4.36.0-rc2. Existing Raw19/Raw21 first-level cycle Covers are supplied as explicit external witnesses, so the scanner skips those already-closed regions while Lean rechecks each witness.

## Exact retained parents and first queries

| Parent | Literal table | Fixed transitions | Holes | First blank-start query | Introduced-state cut |
|---|---|---:|---:|---|---:|
| Raw15 | 1RB_---_1RC_---_0LB_---_---_---_---_---_---_--- | 3 | 9 | B1 after 3 transitions | 3 (A–C) |
| Raw19 | 1RB_---_1RC_---_0LC_---_---_---_---_---_---_--- | 3 | 9 | C1 after 3 transitions | 3 (A–D) |\n| Raw21 | 1RB_---_1RC_---_1LC_---_---_---_---_---_---_--- | 3 | 9 | C1 after 3 transitions | 3 (A–D) |
| Raw26 | 1RB_---_1RC_---_0RD_---_1LA_---_---_---_---_--- | 4 | 8 | B1 after 5 transitions | 4 (A–D) |\n| Raw134RF | 1RB_---_1RC_---_0RD_---_1RE_---_0RF_---_---_--- | 5 | 7 | F0 after 5 transitions | 6 (A–F) |

The tables are taken from the current Canonical40 reconstruction and the current Canonical38 routing snapshot. These files deliberately keep each local cut separate from the global membership gate; a later consumer must prove exact membership in the source-accepted Canonical38 roster before using a local result to alter the global theorem.

The quotient cut enumerates targets with state index at most the current introduced-state cut. The least fresh label represents all still-unused labels with multiplicity 6-cut. Raw15, Raw19, and Raw21 therefore have 16 canonical root branches and a three-label fresh-state multiplicity; Raw26 has 20 canonical root branches and a two-label fresh-state multiplicity; Raw134RF has 24 canonical branches and no fresh label because all six states are introduced. This multiplicity is reflected in openMass and must not be dropped when comparing residual counts.

## Reproduction

With the repository's Lean 4.36.0-rc2 dependencies reconstructed by im-results/agent13-coverage/unpack.py, run one target at a time:

    python im-results/agent1-multiparent-cut/run.py raw15 /tmp/a1-raw15
    python tools/lean_compile_closure.py --source-root /tmp/a1-raw15/generated --workdir /tmp/a1-raw15/work --jobs 4 /tmp/a1-raw15/generated/Raw15.lean

    python im-results/agent1-multiparent-cut/run.py raw19 /tmp/a1-raw19
    python tools/lean_compile_closure.py --source-root /tmp/a1-raw19/generated --workdir /tmp/a1-raw19/work --jobs 4 /tmp/a1-raw19/generated/Raw19.lean

Use raw26 and /tmp/a1-raw26 for the third parent. The generated summary.json reports each first-level branch's unresolved residual count and multiplicity-weighted completion mass, as well as the whole-parent frontier. closed_first_level_children lists branches for which the complete child Cover is emitted as a Lean theorem, not merely a smaller residual mass.

## Evidence boundary

A successful source check establishes a conditional parent refinement at any target T >= 1000, with every remaining exact residual cylinder still explicit. Any child_coverNN theorem is unconditional for that exact first-level child at weighted bound 1000. A parent refinement, zero residual mass, or a locally checked child does not by itself remove a parent from Canonical38: exact membership and the integrated roster theorem are separate gates. No BB(6) upper bound or exact value is claimed by this pilot.

## Current results

- Raw15 and Raw26: see [REPORT.md](REPORT.md) for the exact source-checked first-level child Covers. Raw15 has seven complete child Covers among 16 quotient branches; its corrected combined source check (run 46225853229) proves an exact frontier of 1,906 residual cylinders and weighted mass 1,611,694,335,650. Raw26 has eight among 20. Both parent refinements remain conditional.
- Raw134 E0=0RF: see [Raw134Rf.md](Raw134Rf.md). Its F0 cut source-checks 17/24 first-level child Covers and leaves exactly 1,800 residual cylinders with weighted mass 703,125,000 (12% of the initial quotient mass); the seven open children are all left-moving.
- Raw19: see [Raw19.md](Raw19.md) for the depth-3/depth-4 source-checked parent refinement. It closes 8 of 16 first-level children, with 16,365 residual cylinders and exact weighted residual mass 815,654,296,875 after depth 4.\n- Raw21: see [Raw21.md](Raw21.md) for the depth-4 source-checked parent refinement. It closes 4 of 16 first-level children, with 24,694 residual cylinders and exact weighted residual mass 1,186,230,468,750.\n\n- Raw134RF: see [Raw134RF.md](Raw134RF.md) for the depth-3 source-checked refinement of Raw134's E0=0RF child. It closes 17 of 24 F0 children, leaving 1,800 residual cylinders and weighted mass 703,125,000 (12% of the initial mass); all seven remaining first-level moves go left.\n\nThe Raw19 and Raw21 parent Covers, the Raw134RF child Cover, and their Canonical38 memberships remain open.


## Raw17 and Raw133

See [Raw17-133.md](Raw17-133.md) for the exact parent tables, repository descendant audit, and source-accepted first-hole cuts. Raw17 closes 3/16 first-level children and leaves 224 residual cylinders (weighted mass 3,076,171,875,000); its four fresh-state D branches dominate the frontier. Raw133 closes 0/24 and leaves 576 residual cylinders (mass 140,625,000,000), with no cycle or state closures. Both exact frontier_count/frontier_mass theorems are kernel-checked; prioritize Raw17 depth 3 and defer Raw133 without a new certificate source.


- Raw17 D1=0RE: see [the 0RE parent report](Raw17_0Lc_0Rd_0Rd_0Re.md) and [its E0=0RF subroot](Raw17_0Lc_0Rd_0Rd_0Re_0Rf.md). The parent cut closes 20/24 E0 children and leaves 480 residual cylinders (mass 300,000); the 0RF subroot closes 23/24 F0 children and leaves 24 residuals (mass 600), with only F0=1LE open. These are conditional refinements, not a complete Raw17 Cover or Canonical38 membership proof.


- Raw19 C1=0LB: [the accepted 0LB subtree report](Raw19_0Lb.md). The root cut has 6,920 residual cylinders (weighted mass 15,243,750,000); 11 first-level B1 child Covers are emitted, leaving five open branches. The smallest fresh-state branch is B1=0RD (816 residuals; per-representative mass 637,500,000), attempted as run 46237633543 but failed; no result is claimed, and the failure must be inspected before retry. The root-scoped axiom gate passed; this remains a conditional refinement, not a complete Raw19 Cover.
