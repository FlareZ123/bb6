#!/usr/bin/env python3
"""Recover and extend the exact residual search for the D0=14,D1=19 child.

The ordinary child search left 17 rows after its default one-/two-block sweep
synthesis.  This diagnostic replays the deterministic discovery with a doubled
trace, candidate, gap, and path budget.  Failed two-block searches become
explicit sentinel leaves so the traversal can finish and persist every
residual.  Sentinels are filtered from both the generated Lean bank and the
KnownRows roster; only real synthesized proofs are emitted.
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


def deep_solve(row, blocks=1, N=None):
    if N is None:
        N = 2000 if blocks == 1 else 4000
    trace = sweep_synth.trace(row, N)
    max_gap = 4000 if blocks == 1 else 4000
    candidates = sweep_synth.candidates(trace, blocks, maxgap=max_gap)
    limit = 1000 if blocks == 1 else 2000
    max_steps = 10000 if blocks == 1 else 30000
    for i, (t, f, base, slope) in enumerate(candidates[:limit]):
        if not base or not slope:
            continue
        path = sweep_synth.find_path(row, f, base, slope, max_steps, blocks)
        if path:
            return (t, f, base, slope, *path), len(candidates), i
    return None, len(candidates), min(limit, len(candidates))


def main() -> None:
    if len(sys.argv) != 2:
        raise SystemExit("usage: probe_orbit_child_residuals.py OUTPUT_DIR")
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)

    unresolved: set[tuple[int, ...]] = set()
    real_dynamic_proofs = []
    original_write_bank = dynamic_sweep_bank.write_bank

    def capture_failed_synthesis(row, blocks=1, N=None):
        result, candidate_count, index = deep_solve(row, blocks, N)
        if result is None and blocks == 2:
            unresolved.add(tuple(row))
            # discover only inspects res[0] and res[2:4] for this progress line.
            sentinel = ("UNRESOLVED_PROBE_SENTINEL", None, 0, 0)
            return sentinel, candidate_count, index
        return result, candidate_count, index

    def write_only_real_proofs(prefix, proofs, outdir):
        real = [(row, proof) for row, proof in proofs if tuple(row) not in unresolved]
        real_dynamic_proofs.extend(real)
        if real:
            return original_write_bank(prefix, real, outdir)

    sweep_synth.solve = capture_failed_synthesis
    dynamic_sweep_bank.write_bank = write_only_real_proofs

    log = io.StringIO()
    with contextlib.redirect_stdout(log):
        _, weighted_bound = orbit.discover(14, 7, 19, str(out))

    discovery_log = log.getvalue()
    (out / "discovery.log").write_text(discovery_log)

    unresolved_rows = sorted(unresolved)
    unresolved_set = set(unresolved_rows)
    all_rows_path = out / "Box27Orbit14V19KnownRows.json"
    all_rows = json.loads(all_rows_path.read_text())
    valid_rows = [tuple(row) for row in all_rows if tuple(row) not in unresolved_set]
    all_rows_path.write_text(json.dumps([list(row) for row in valid_rows], indent=2) + "\n")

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
        "default_search": {"trace_1block": 1000, "trace_2block": 2000, "candidates_1block": 500, "candidates_2block": 1000, "path_1block": 5000, "path_2block": 15000},
        "extended_search": {"trace_1block": 2000, "trace_2block": 4000, "candidate_gap": 4000, "candidates_1block": 1000, "candidates_2block": 2000, "path_1block": 10000, "path_2block": 30000},
        "new_dynamic_proofs": len(real_dynamic_proofs),
        "unresolved_rows": len(unresolved_rows),
        "unresolved_physical_mass": residual_mass,
        "note": "UNRESOLVED_PROBE_SENTINEL entries are diagnostic only and are filtered from the Lean proof bank and KnownRows roster.",
    }
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    (out / "unresolved_rows.json").write_text(json.dumps(residuals, indent=2) + "\n")
    (out / "new_dynamic_rows.json").write_text(json.dumps([list(row) for row, _ in real_dynamic_proofs], indent=2) + "\n")

    print(json.dumps(summary, indent=2))
    for item in residuals:
        print("UNRESOLVED", item["row"], "holes", item["holes"], "sim2000", item["simulate_2000"])


if __name__ == "__main__":
    main()
