#!/usr/bin/env python3
"""Try two-sided stack-automaton certificates on the exact D14/D19 residuals.

The residual roster is taken from the completed probe artifact, not rediscovered.
A successful certificate is checked by Lean's TwoSidedAutomata.check; the Python
closure search is only an untrusted certificate generator.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import shutil
from pathlib import Path

import dynamic_sweep_bank as dynamic
import generate_12v19_first_far as far
import generate_orbit_child as orbit
from compact_join import compact

PREFIX = "Box27Orbit14V19"
WIDTHS = (19, 20, 21, 22, 23, 24)
LIMIT = 150_000


def unique_file(root: Path, name: str) -> Path:
    hits = list(root.rglob(name))
    if len(hits) != 1:
        raise RuntimeError(f"expected one {name} under {root}, found {hits}")
    return hits[0]


def install_bank(out: Path, module_names: list[str], entries: list[str]) -> None:
    bank_path = out / (PREFIX + "Bank.lean")
    if not bank_path.exists():
        dynamic.write_bank(PREFIX, [], out)
    source = bank_path.read_text()
    i = source.index("def bank (B : Nat)")
    j = source.index("def known (B : Nat)")
    header = source[:i]
    bank_body = source[i:j]
    marker = (
        "def bank (B : Nat) : Array (Certified B) := "
        "BB6.Agent49.Box27ReturnBank.bank B ++ #["
    )
    if marker not in bank_body:
        raise RuntimeError("unexpected generated proof-bank format")
    synth = bank_body.replace(
        marker,
        "def synthBank (B : Nat) : Array (Certified B) := #[",
        1,
    )
    imports = "".join(f"import {name}\n" for name in module_names)
    fixed = (
        "def fixedBank (B : Nat) : Array (Certified B) := "
        "BB6.Agent49.Box27ReturnBank.bank B ++ #[\n  "
        + ",\n  ".join(entries)
        + "\n]\n"
    )
    rest = (
        "def bank (B : Nat) : Array (Certified B) := "
        "fixedBank B ++ synthBank B\n\n"
        + source[j:]
    )
    bank_path.write_text(imports + header + fixed + synth + rest)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("residuals_dir", type=Path)
    parser.add_argument("output_dir", type=Path)
    args = parser.parse_args()

    residuals_dir = args.residuals_dir
    out = args.output_dir
    out.mkdir(parents=True, exist_ok=True)

    residuals_path = unique_file(residuals_dir, "unresolved_rows.json")
    items = json.loads(residuals_path.read_text())
    rows = [tuple(item["row"]) for item in items]
    if len(rows) != 17 or any(len(row) != 12 or row.count(-1) != 1 for row in rows):
        raise RuntimeError(f"unexpected D14/D19 residual roster: {len(rows)} rows")

    known_path = unique_file(residuals_dir, PREFIX + "KnownRows.json")
    artifact_known = [tuple(row) for row in json.loads(known_path.read_text())]
    base_rows = [tuple(row) for row in orbit.KNOWN_ROWS]
    if artifact_known[:len(base_rows)] != base_rows:
        raise RuntimeError("probe artifact's known-row prefix differs from Box27ReturnBank")

    dynamic_rows = artifact_known[len(base_rows):]
    dynamic_path = unique_file(residuals_dir, "new_dynamic_rows.json")
    dynamic_rows_file = [tuple(row) for row in json.loads(dynamic_path.read_text())]
    if dynamic_rows != dynamic_rows_file:
        raise RuntimeError("probe KnownRows suffix differs from its dynamic-proof roster")

    # Reuse the already generated dynamic proof modules and bank from the probe.
    for path in residuals_dir.rglob("*.lean"):
        shutil.copy2(path, out / path.name)
    shutil.copy2(residuals_path, out / "unresolved_rows.json")
    shutil.copy2(known_path, out / (PREFIX + "KnownRows.probe.json"))
    shutil.copy2(dynamic_path, out / "new_dynamic_rows.json")

    proven = set(base_rows) | set(dynamic_rows)
    extra_rows: list[tuple[int, ...]] = []
    bank_entries: list[str] = []
    module_names: list[str] = []
    attempts: list[dict] = []
    successes: list[dict] = []
    failures: list[dict] = []

    for index, row in enumerate(rows):
        if row in proven:
            successes.append({"row": list(row), "status": "already-in-proof-bank"})
            continue

        if any(value == 0 for value in row if value != -1):
            raise RuntimeError(f"unexpected halt code in residual row {row}")
        codes = tuple(0 if value == -1 else value for value in row)

        result = None
        used_width = None
        for width in WIDTHS:
            far.CODES = codes
            far.WIDTH = width
            far.MASK = (1 << width) - 1
            far.LIMIT = LIMIT
            try:
                result = far.close()
            except Exception as exc:
                attempts.append({
                    "row": list(row),
                    "width": width,
                    "outcome": "not-closed",
                    "detail": repr(exc)[:500],
                })
                continue
            used_width = width
            break

        if result is None:
            failures.append({"row": list(row), "status": "no-finite-stack-closure"})
            continue

        tabs, dfa, edges, todo = result
        module = f"Box27D14V19FAR{index:02d}"
        source = far.emit(tabs, dfa, edges, todo)
        source = source.replace("Box27D12V19FirstFAR", module)
        source = source.replace("19-bit shift-register", f"{used_width}-bit shift-register")
        source = source.replace("12/19 row", "14/19 residual row")
        path = out / (module + ".lean")
        path.write_text(source)
        module_names.append(module)
        successes.append({
            "row": list(row),
            "status": "generated",
            "module": module,
            "width": used_width,
            "left_stack_states": len(tabs[0]),
            "right_stack_states": len(tabs[1]),
            "joint_states": len(todo),
            "lean_sha256": hashlib.sha256(source.encode()).hexdigest(),
        })

        entry = f"fromNever B BB6.Agent49.{module}.table BB6.Agent49.{module}.never"
        conjugate_entry = (
            f"conjugate B (fromNever B BB6.Agent49.{module}.table "
            f"BB6.Agent49.{module}.never)"
        )
        for new_row, expression in (
            (row, entry),
            (orbit.ef_conjugate(row), conjugate_entry),
        ):
            if new_row not in proven:
                proven.add(new_row)
                extra_rows.append(new_row)
                bank_entries.append(expression)

    all_rows_closed = all(row in proven for row in rows)
    orbit.KNOWN_ROWS = tuple(base_rows + extra_rows + dynamic_rows)

    if module_names or all_rows_closed:
        install_bank(out, module_names, bank_entries)

    all_closed = False
    discovery_error = None
    if all_rows_closed:
        original_write_bank = dynamic.write_bank

        def reject_new_dynamic(prefix, proofs, output):
            if proofs:
                raise RuntimeError(
                    f"replay unexpectedly synthesized {len(proofs)} new dynamic rows"
                )
            return None

        dynamic.write_bank = reject_new_dynamic
        try:
            tree, bound = orbit.discover(14, 7, 19, str(out))
            orbit.emit(14, 7, 19, tree, bound, out, dynamic=True)
            compact(out / (PREFIX + "Source.lean"))
            all_closed = True
        except Exception as exc:
            discovery_error = repr(exc)[:1000]
        finally:
            dynamic.write_bank = original_write_bank

    theorem_names: list[str] = []
    root_files: list[Path] = []
    for module in module_names:
        theorem_names.extend([
            f"BB6.Agent49.{module}.checked",
            f"BB6.Agent49.{module}.never",
        ])

    if module_names or all_closed:
        theorem_names.append(f"BB6.Agent49.{PREFIX}Bank.knownGood")
        root_files = [out / (PREFIX + "Bank.lean")]

    if all_closed:
        theorem_names.extend([
            f"BB6.Agent49.{PREFIX}.bound",
            f"BB6.Agent49.{PREFIX}.source_bound",
        ])
        root_files = [out / (PREFIX + "Source.lean")]

    (out / "theorems.txt").write_text(
        "".join(name + "\n" for name in theorem_names)
    )
    (out / "roots.txt").write_text(
        "".join(str(path.resolve()) + "\n" for path in root_files)
    )
    (out / "all_closed.txt").write_text("true\n" if all_closed else "false\n")

    status = {
        "d0": 14,
        "query_slot": 7,
        "d1": 19,
        "residual_rows": len(rows),
        "covered_rows": sum(row in proven for row in rows),
        "all_rows_closed": all_rows_closed,
        "child_source_generated": all_closed,
        "attempts": attempts,
        "successes": successes,
        "failures": failures,
        "discovery_error": discovery_error,
        "weighted_bound_candidate": 455,
        "widths_tried": list(WIDTHS),
        "shift_register_state_limit": LIMIT,
    }
    (out / "status.json").write_text(json.dumps(status, indent=2) + "\n")
    print(json.dumps(status, indent=2), flush=True)


if __name__ == "__main__":
    main()
