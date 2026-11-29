# Parameterized first-hole cut pilot: Raw15 and Raw26

This pilot reuses the exact persistent side scanner from Agent32's Raw30 work and the generic Agent46CanonicalCut.bound_of_residuals proof adapter. It does not introduce a new proof calculus or a new workflow. The C++ generator is untrusted discovery; every split, cycle, state-mask closure, residual count, and weighted completion mass is rechecked by Lean 4.36.0-rc2.

## Exact retained parents and first queries

| Parent | Literal table | Fixed transitions | Holes | First blank-start query | Introduced-state cut |
|---|---|---:|---:|---|---:|
| Raw15 | 1RB_---_1RC_---_0LB_---_---_---_---_---_---_--- | 3 | 9 | B1 after 3 transitions | 3 (A–C) |
| Raw26 | 1RB_---_1RC_---_0RD_---_1LA_---_---_---_---_--- | 4 | 8 | B1 after 5 transitions | 4 (A–D) |

The tables are taken from the current Canonical40 reconstruction and the current Canonical38 routing snapshot. These files deliberately keep the local cut separate from the global membership gate; a later consumer must prove exact membership in the source-accepted Canonical38 roster before using either local result to alter the global theorem.

The quotient cut enumerates targets with state index at most the current introduced-state cut. The least fresh label represents all still-unused labels with multiplicity 6-cut. Raw15 therefore has 16 canonical root branches and a three-label fresh-state multiplicity; Raw26 has 20 canonical root branches and a two-label fresh-state multiplicity. This multiplicity is reflected in openMass and must not be dropped when comparing residual counts.

## Reproduction

With the repository's Lean 4.36.0-rc2 dependencies reconstructed by im-results/agent13-coverage/unpack.py, run one target at a time:

    python im-results/agent1-multiparent-cut/run.py raw15 /tmp/a1-raw15
    python tools/lean_compile_closure.py --source-root /tmp/a1-raw15/generated --workdir /tmp/a1-raw15/work --jobs 4 /tmp/a1-raw15/generated/Raw15.lean

Use raw26 and /tmp/a1-raw26 for the second parent. The generated summary.json reports each first-level branch's unresolved residual count and multiplicity-weighted completion mass, as well as the whole-parent frontier. closed_first_level_children lists branches for which the complete child Cover is emitted as a Lean theorem, not merely a smaller residual mass.

## Evidence boundary

A successful source check establishes a conditional parent refinement at any target T >= 1000, with every remaining exact residual cylinder still explicit. Any child_coverNN theorem is unconditional for that exact first-level child at weighted bound 1000. A parent refinement, zero residual mass, or a locally checked child does not by itself remove Raw15 or Raw26 from Canonical38: exact membership and the integrated roster theorem are separate gates. No BB(6) upper bound or exact value is claimed by this pilot.


## Current source-accepted result

See [REPORT.md](REPORT.md) for the exact source-checked first-level child Covers. Raw15 has seven complete child Covers among 16 quotient branches; Raw26 has eight among 20. Both parent refinement theorems retain explicit residual frontiers and are conditional, not complete parent Covers. Formal Canonical38 membership remains a separate pending gate.
