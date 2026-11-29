#!/usr/bin/env python3
"""Deeper, parameterized scanner-certificate search.

This is still untrusted discovery. The generated Lean module independently
checks every local rule, finite product edge, blank entry, and positive-cost
return against the exact table_for(leaf_id) source table.
"""
import os
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "agent16-raw44"))
sys.path.insert(0, str(here))

from generate_scanner_proofs import table_for, gen
from scan_discover import parse, discover, getstages, learn

leaf_id = int(sys.argv[1])
table = table_for(leaf_id)
depth = int(os.getenv("RAW44_SEARCH_DEPTH", "16"))
steps = int(os.getenv("RAW44_SEARCH_STEPS", "1000"))
stage_steps = int(os.getenv("RAW44_STAGE_STEPS", "500000"))
stage_limit = int(os.getenv("RAW44_STAGE_LIMIT", "50"))

machine = parse(table)
stages = getstages(machine, stage_steps)
candidate = discover(
    machine,
    stages,
    maxdepth=depth,
    maxsteps=steps,
    stage_limit=stage_limit,
)
certificate = learn(candidate) if candidate is not None else None
if certificate is None:
    raise SystemExit(
        "No inductive scanner candidate found "
        f"(depth={depth}, steps={steps}, stage_steps={stage_steps}, "
        f"stage_limit={stage_limit})"
    )
print(gen(leaf_id, certificate, table), end="")
