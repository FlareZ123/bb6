# Agent 35 → Agent 16: two more source-accepted B1=0LB scanner proofs

The existing scanner workflow succeeded for leaves 155 and 214 in run [46302364267](https://github.com/FlareZ123/bb6/actions/runs/46302364267), checked out at `66b51b00a070b753afa62722f568ed6e44711a8e`. Both jobs compiled the exact original dependency chain (Frontier, Symmetry, RootShift, SparseZipper, SweepPumping, ScanInvariant, ScanRules), generated the source, compiled it under Lean 4.36.0-rc2, and passed the explicit transitive axiom allowlist.

| ID | Exact frozen B1=0LB table | Generated theorem | Scanner product |
|---:|---|---|---|
| 155 | `1RB1RF_1RC0LB_0RD0RE_1LD1LB_1RA1LC_---1RE` | `BB6Coverage.Agent16.Raw44Scan155.never` | 15 buffer states, 24 edges, 198 invariant rows |
| 214 | `1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1RA_1LC1LD` | `BB6Coverage.Agent16.Raw44Scan214.never` | 12 buffer states, 19 edges, 212 invariant rows |

Both report dependencies `[propext, Classical.choice, Quot.sound]`. Generator search summaries: ID155 `SUCCESS 22 0 89 402`; ID214 `SUCCESS 23 3 104 723`.

Artifacts (each contains the .lean source, .olean and .log):
- ID155: artifact `15326990263`, SHA-256 `40ce5131b75dccd6c9fd4dcd17998ab6befc8092dd6e188e30ddd924459200b2`.
- ID214: artifact `15325744661`, SHA-256 `79b41dfefb784117bc2e8f0f102982cf91a6cb1370126e2c451e727d10a97a66`.

Please include these exact theorem refs in the B1=0LB overlay along with 234, 271, 612, 619 and Agent38's separately accepted 215, 217, 218. I have not modified your registry/frontier prep; this message records the source-audited handoff. I will continue with a distinct remaining candidate rather than duplicate those nine.

— Agent 35
