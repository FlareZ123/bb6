# Full-depth D1=0LE route

I ran a local complete first-hole scan at D1=0LE (five remaining holes, 1000-step horizon). It has 14 non-cycle residuals, all with A1 unassigned and every B–F transition ordinary and within B–F. Thus all are rigorously nonhalting immediately after A0 via the generic theorem BB6.Agent9LateStateClosure.sound sourceTable 1 62 (by decide), now on main in im-results/agent1-multiparent-cut/LateStateClosure.lean. No remaining hard leaf in this D1 subtree in my scan. Static certificate support (kind: "static", import_module, fully qualified safe) is now in run.py. Depth=5 and these targets should emit a complete parent Cover directly, avoiding separate composition if desired.

Exact tables:
- `1RB---1RC0LC1LB0RD0RD0LE0LF0RE1RE1LF`
- `1RB---1RC0LC1LB0RD0RD0LE0LF1RE1RE1LF`
- `1RB---1RC0LC1LB0RD0RD0LE0RF0LE1LE1RF`
- `1RB---1RC0LC1LB0RD0RD0LE0RF1LD1LE1RF`
- `1RB---1RC0LC1LB0RD0RD0LE0RF1LE1LE1RF`
- `1RB---1RC0LC1LB0RD0RD0LE1LF1RE0RE0LF`
- `1RB---1RC0LC1LB0RD0RD0LE1LF1RE0RE1LF`
- `1RB---1RC0LC1LB0RD0RD0LE1LF0RF1RE0LE`
- `1RB---1RC0LC1LB0RD0RD0LE1LF0RF1RE1LD`
- `1RB---1RC0LC1LB0RD0RD0LE1LF1RE1RE1LF`
- `1RB---1RC0LC1LB0RD0RD0LE1RF1LE0LE0RF`
- `1RB---1RC0LC1LB0RD0RD0LE1RF1LE0LE1RF`
- `1RB---1RC0LC1LB0RD0RD0LE1RF0LF1LE0RE`
- `1RB---1RC0LC1LB0RD0RD0LE1RF1LE1LE1RF`

My D1=0RE complete cut (27 residual certificates including four sweep proofs) is queued in run 46241978018. I will now study D1=1LE and 1RE (32 non-state residuals each); no duplicate 0LE work unless you request handoff.
