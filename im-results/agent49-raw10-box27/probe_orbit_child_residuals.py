#!/usr/bin/env python3
"""Recover the exact unresolved rows of a dynamic Box27 child search.

This is a diagnostic-only wrapper around generate_orbit_child.discover.  It
runs the deterministic 14/19 discovery again, but replaces failed two-block
synthesis with a sentinel leaf so the traversal can finish and persist every
residual row.  Sentinel leaves are never emitted as Lean proofs.
"""
from __future__ import annotations

import contextlib
import io
import json
import sys
from pathlib import Path

import dynamic_sweep_bank
import generate_orbit_child as orbit
import sweep_synth


def main() -> None:
    if len(sys.argv) != 2:
        raise SystemExit("usage: probe_orbit_child_residuals.py OUTPUT_DIR")
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)

    unresolved: set[tuple[int, ...]] = set()
    original_solve = sweep_synth.solve

    def capture_failed_synthesis(row, blocks=1, N=None):
        result = original_solve(row, blocks, N)
        if result[0] is None and blocks == 2:
            unresolved.add(tuple(row))
            # generate_orbit_child only inspects res[0] and res[2:4] for its
            # progress line.  This sentinel is diagnostic data, not a proof.
            sentinel = ("UNRESOLVED_PROBE_SENTINEL", None, 0, 0)
            return sentinel, result[1], result[2]
        return result

    sweep_synth.solve = capture_failed_synthesis
    dynamic_sweep_bank.write_bank = lambda *args, **kwargs: None

    log = io.StringIO()
    with contextlib.redirect_stdout(log):
        _, weighted_bound = orbit.discover(14, 7, 19, str(out))

    discovery_log = log.getvalue()
    (out / "discovery.log").write_text(discovery_log)

    unresolved_rows = sorted(unresolved)
    unresolved_set = set(unresolved_rows)
    all_rows_path = out / "Box27Orbit14V19KnownRows.json"
    all_rows = json.loads(all_rows_path.read_text())
    initial_rows = orbit.initial_known_rows(14, 19)
    synthesized_rows = [
        tuple(row) for row in all_rows[len(initial_rows):]
        if tuple(row) not in unresolved_set
    ]

    residuals = []
    for row in unresolved_rows:
        sim = orbit.simulate(row, 2000)
        residuals.append({
            "row": list(row),
            "holes": row.count(-1),
            "physical_mass": 25 ** row.count(-1),
            "simulate_2000": sim,
        })

    residual_mass = sum(item["physical_mass"] for item in residuals)
    summary = {
        "d0": 14,
        "query_slot": 7,
        "d1": 19,
        "weighted_bound_candidate": weighted_bound,
        "initial_known_rows": len(initial_rows),
        "synthesized_rows": len(synthesized_rows),
        "unresolved_rows": len(unresolved_rows),
        "unresolved_physical_mass": residual_mass,
        "note": "UNRESOLVED_PROBE_SENTINEL entries are diagnostic only and are not Lean proofs.",
    }
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    (out / "unresolved_rows.json").write_text(json.dumps(residuals, indent=2) + "\n")
    (out / "synthesized_rows.json").write_text(json.dumps([list(r) for r in synthesized_rows], indent=2) + "\n")
    all_rows_path.unlink(missing_ok=True)

    print(json.dumps(summary, indent=2))
    for item in residuals:
        print("UNRESOLVED", item["row"], "holes", item["holes"], "sim2000", item["simulate_2000"])


if __name__ == "__main__":
    main()
