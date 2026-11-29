#!/usr/bin/env python3
"""Recover and extend the exact residual search for the D0=14,D1=19 child.

The ordinary child search left 17 rows after its default one-/two-block sweep
synthesis. This diagnostic doubles the old budgets and adds an exact
three-synchronized-block insertion search. Failed searches become explicit
sentinel leaves so the traversal can finish and persist every residual.
Sentinels are filtered from the Lean proof bank and KnownRows roster.
"""
from __future__ import annotations

import contextlib
import io
import json
import random
import sys
from pathlib import Path

import dynamic_sweep_bank
import generate_orbit_child as orbit
import sweep_synth


def self_test_three_block_insertions() -> None:
    y = (0, 1, 0, 1)
    a, b, c = (1,), (0, 1), (1, 1)
    x = y[:1] + a + y[1:2] + b + y[2:3] + c + y[3:]
    z = y[:1] + a * 2 + y[1:2] + b * 2 + y[2:3] + c * 2 + y[3:]
    assert any(t.at(1) == x and t.at(2) == z
               for t in sweep_synth.insertions_k(y, x, z, 3))

    # Deterministic property test: every generated k-block insertion must be
    # recovered as some exact Tape, including ambiguous segmentations.
    rng = random.Random(49027)
    for k in (3, 4):
        for _ in range(100):
            base = tuple(rng.randrange(2) for _ in range(rng.randrange(0, 9)))
            cuts = sorted(rng.randrange(len(base) + 1) for _ in range(k))
            blocks = tuple(
                tuple(rng.randrange(2) for _ in range(rng.randrange(1, 4)))
                for _ in range(k)
            )
            fixed = []
            previous = 0
            for cut in cuts:
                fixed.append(base[previous:cut])
                previous = cut
            fixed.append(base[previous:])
            x = sum((f + b for f, b in zip(fixed, blocks)), ()) + fixed[-1]
            z = sum((f + b * 2 for f, b in zip(fixed, blocks)), ()) + fixed[-1]
            assert any(t.at(1) == x and t.at(2) == z
                       for t in sweep_synth.insertions_k(base, x, z, k))


def search(row, blocks, N, max_gap, limit, max_steps):
    trace = sweep_synth.trace(row, N)
    candidates = sweep_synth.candidates(trace, blocks, maxgap=max_gap)
    for i, (t, f, base, slope) in enumerate(candidates[:limit]):
        if not base or not slope:
            continue
        path = sweep_synth.find_path(row, f, base, slope, max_steps, blocks)
        if path:
            return (t, f, base, slope, *path), len(candidates), i
    return None, len(candidates), min(limit, len(candidates))


def deep_solve(row, blocks=1, N=None):
    if blocks == 1:
        return search(row, 1, N or 2000, 4000, 1000, 10000)
    # Preserve the original one-/two-block search order, then try three
    # synchronized growing blocks with a larger trace and path budget.
    result2 = search(row, 2, N or 4000, 4000, 2000, 30000)
    if result2[0] is not None:
        return result2
    result3 = search(row, 3, 6000, 6000, 3000, 60000)
    if result3[0] is not None:
        return result3
    result4 = search(row, 4, 8000, 8000, 1000, 40000)
    if result4[0] is not None:
        return result4
    return None, result2[1] + result3[1] + result4[1], result4[2]


def main() -> None:
    if len(sys.argv) != 2:
        raise SystemExit("usage: probe_orbit_child_residuals.py OUTPUT_DIR")
    self_test_three_block_insertions()
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)

    unresolved: set[tuple[int, ...]] = set()
    real_dynamic_proofs = []
    original_write_bank = dynamic_sweep_bank.write_bank

    def capture_failed_synthesis(row, blocks=1, N=None):
        result, candidate_count, index = deep_solve(row, blocks, N)
        if result is None and blocks == 2:
            unresolved.add(tuple(row))
            # discover only inspects res[0] and res[2:4] for its progress line.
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

    summary = {
        "d0": 14,
        "query_slot": 7,
        "d1": 19,
        "weighted_bound_candidate": weighted_bound,
        "search_budgets": {
            "one_block": {"trace": 2000, "max_gap": 4000, "candidates": 1000, "path_nodes": 10000},
            "two_block": {"trace": 4000, "max_gap": 4000, "candidates": 2000, "path_nodes": 30000},
            "three_block": {"trace": 6000, "max_gap": 6000, "candidates": 3000, "path_nodes": 60000, "max_growth": 24},
            "four_block": {"trace": 8000, "max_gap": 8000, "candidates": 1000, "path_nodes": 40000, "max_growth": 24},
        },
        "new_dynamic_proofs": len(real_dynamic_proofs),
        "unresolved_rows": len(unresolved_rows),
        "unresolved_physical_mass": sum(item["physical_mass"] for item in residuals),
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
