#!/usr/bin/env python3
"""Find Agent46 AutoPump certificates for the hard leaves of one Raw44 B1 branch."""
from __future__ import annotations

import hashlib
import importlib.util
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
AUTOPUMP_PATH = HERE.parent / "agent48-raw139-f1-oneLA" / "autopump.py"


def load_autopump():
    spec = importlib.util.spec_from_file_location("bb6_raw44_autopump", AUTOPUMP_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {AUTOPUMP_PATH}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def parse_table(text: str) -> list[int]:
    compact = text.replace("_", "")
    if len(compact) != 36:
        raise ValueError(f"expected 12 three-character slots, got {len(compact)}: {text}")
    result = []
    for i in range(0, 36, 3):
        token = compact[i:i + 3]
        if token == "---":
            result.append(-1)
        else:
            if len(token) != 3 or token[0] not in "01" or token[1] not in "LR" or token[2] not in "ABCDEF":
                raise ValueError(f"invalid transition token {token!r} in {text}")
            result.append(4 * (ord(token[2]) - 65) + 2 * int(token[0]) + (1 if token[1] == "R" else 0))
    return result


def word(xs):
    def flatten(value):
        if value is None or value == "":
            return []
        if hasattr(value, "p"):
            return flatten(value.p)
        if isinstance(value, str):
            if any(ch not in "01" for ch in value):
                raise ValueError(f"invalid bit word {value!r}")
            return [int(ch) for ch in value]
        if isinstance(value, (tuple, list)):
            return [item for part in value for item in flatten(part)]
        return [int(value)]
    return flatten(xs)


def main() -> None:
    if len(sys.argv) != 5:
        raise SystemExit("usage: prepare_top_b1_autopump.py OUT_DIR HISTORY_WINDOW B1_LABEL BOUND")
    out = pathlib.Path(sys.argv[1]).resolve()
    window = int(sys.argv[2])
    b1 = sys.argv[3]
    bound = int(sys.argv[4])
    out.mkdir(parents=True, exist_ok=True)
    probe_dir = out / "probe"
    subprocess.run(
        ["node", str(HERE / "generate_top_b1_branch.cjs"), str(probe_dir), str(window), b1, str(bound)],
        check=True,
    )
    probe_path = probe_dir / "Raw44TopB1Probe.json"
    data = json.loads(probe_path.read_text())
    hard = data["hard"]
    autopump = load_autopump()
    rows = []
    failures = []
    for i, item in enumerate(hard):
        table = item["table"]
        found = autopump.find(parse_table(table), lim=2000)
        if found is None:
            failures.append({"index": i, "table": table, "holes_remaining": item["holes_remaining"]})
            continue
        entry, family, solution = found
        ops, _end = solution
        groups = []
        pump_cost = 0
        step_cost = 0
        for op in ops:
            if op[0] == "step":
                step_cost += 1
                continue
            if len(op[3]) == 9:
                side, _state, source_prefix, dest_prefix, pattern, output, _k, source_tail, dest_tail = op[3]
            elif len(op[3]) == 8:
                side, source_prefix, dest_prefix, pattern, output, _k, source_tail, dest_tail = op[3]
            else:
                raise ValueError(f"unexpected AutoPump operation shape: {op[3]!r}")
            if side == "L":
                lp, rp, lt, rt = source_prefix, dest_prefix, source_tail, dest_tail
            else:
                lp, rp, lt, rt = dest_prefix, source_prefix, dest_tail, source_tail
            k = len(pattern)
            groups.append([
                side, word(lp), word(rp), word(pattern), word(output),
                word(lt), word(rt), k,
            ])
            pump_cost += 2 ** (k + 1) - 1
        family_data = [family[0], word(family[1]), word(family[2])]
        rows.append([
            i, table.replace("_", ""), entry, family_data,
            pump_cost, step_cost, groups,
        ])
    payload = "".join(json.dumps(row, separators=(",", ":")) + "\n" for row in rows)
    output_path = out / (b1 + "-autopump-certs.jsonl")
    output_path.write_text(payload)
    digest = hashlib.sha256(payload.encode()).hexdigest()
    summary = {
        "b1": b1,
        "bound": bound,
        "history_window": window,
        "residuals": len(hard),
        "certificates_found": len(rows),
        "failures": failures,
        "sha256": digest,
        "certificates": str(output_path),
        "probe": str(probe_path),
    }
    (out / (b1 + "-autopump-summary.json")).write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, sort_keys=True))
    if failures:
        raise SystemExit(f"AutoPump failed to close {len(failures)} of {len(hard)} residuals")


if __name__ == "__main__":
    main()
