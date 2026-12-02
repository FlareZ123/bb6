#!/usr/bin/env python3
"""Split frozen D104 generated proof banks into independently checkable certificates.

The exact original source inventory is verified before any change. No machine
literal, certificate, namespace or proof body is changed. The old bank module
becomes a thin import/axiom-report wrapper, so all generated Cover consumers
retain their exact imports and theorem names. The derived inventory is separately
hashed; old object reuse still requires the normal transitive source identities.
"""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

BANK = re.compile(r"Raw36D104(Inherited|Extra)([0-9]{3})")
BLOCK = re.compile(r"(?ms)^namespace M([0-9]+)\n.*?^end M\1\n")
def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def split_bank(root, name):
    match = BANK.fullmatch(name)
    if not match:
        raise ValueError(f"invalid bank name: {name}")
    stem = "Raw36D104" + match[1]
    ns = "BB6.Agent31D104." + stem
    start = int(match[2]) * 8
    expected_count = min(8, (1368 if match[1] == "Inherited" else 75) - start)
    if expected_count <= 0:
        raise ValueError(f"out-of-range bank: {name}")
    path = root / (name + ".lean")
    source = path.read_text()
    imports = "import TwoSidedAutomata\nimport FARCheck\n"
    options = "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
    header = imports + options + f"namespace {ns}\nopen BB6Coverage\n"
    footer = f"end {ns}\n"
    matches = list(BLOCK.finditer(source))
    blocks = [m.group(0) for m in matches]
    ids = [int(m[1]) for m in matches]
    if ids != list(range(start, start + expected_count)):
        raise ValueError(f"{name}: unexpected namespace roster {ids}")
    if source != header + "".join(blocks) + footer:
        raise ValueError(f"{name}: source is not the exact expected emitter form")
    shards = []
    certificate_shards = []
    for i, block in zip(ids, blocks):
        if block.count("#print axioms never\n") != 1 or block.count("def table : PartialMachine :=") != 1:
            raise ValueError(f"{name}.M{i}: unexpected certificate shape")
        body = block.splitlines()
        if body[0] != f"namespace M{i}" or body[-1] != f"end M{i}":
            raise ValueError(f"{name}.M{i}: namespace boundary mismatch")
        inner = body[1:-1]
        table_lines = [line for line in inner if line.startswith("def table : PartialMachine :=")]
        cert_lines = [line for line in inner if line.startswith("def cert : ")]
        row_entries = []
        for line in inner:
            row_match = re.match(r"theorem row([0-9]+) :", line)
            if row_match:
                row_entries.append((int(row_match.group(1)), line))
        if len(table_lines) != 1 or len(cert_lines) != 1 or [j for j, _ in row_entries] != list(range(12)):
            raise ValueError(f"{name}.M{i}: expected table, cert and row0..row11")
        rc_idx = next((j for j, line in enumerate(inner) if line.startswith("theorem rows_checked :")), None)
        checked_idx = next((j for j, line in enumerate(inner) if line.startswith("theorem checked :")), None)
        never_idx = next((j for j, line in enumerate(inner) if line.startswith("theorem never ")), None)
        if rc_idx is None or checked_idx is None or never_idx is None or not rc_idx < checked_idx < never_idx:
            raise ValueError(f"{name}.M{i}: missing ordered rows_checked/checked/never")
        rows_checked = "\n".join(inner[rc_idx:checked_idx])
        checked = "\n".join(inner[checked_idx:never_idx])
        never_and_print = "\n".join(inner[never_idx:])
        if not never_and_print.endswith("#print axioms never"):
            raise ValueError(f"{name}.M{i}: missing final axiom report")
        module = f"{name}M{i:04d}"
        base_module = module + "Base"
        base_path = root / (base_module + ".lean")
        wrapper_path = root / (module + ".lean")
        if base_path.exists():
            raise ValueError(f"refusing to overwrite {base_path}")
        row_modules = []
        base_source = header + f"namespace M{i}\n" + table_lines[0] + "\n" + cert_lines[0] + "\n" + f"end M{i}\n" + footer
        base_path.write_text(base_source)
        for row_id, row_line in row_entries:
            row_module = f"{module}Row{row_id:02d}"
            row_path = root / (row_module + ".lean")
            if row_path.exists():
                raise ValueError(f"refusing to overwrite {row_path}")
            row_source = imports + f"import {base_module}\n" + options + f"namespace {ns}\nopen BB6Coverage\nnamespace M{i}\n" + row_line + "\n" + f"end M{i}\n" + footer
            row_path.write_text(row_source)
            row_modules.append(row_module)
        wrapper_source = imports + f"import {base_module}\n" + "".join(f"import {row_module}\n" for row_module in row_modules)
        wrapper_source += options + f"namespace {ns}\nopen BB6Coverage\nnamespace M{i}\n"
        wrapper_source += rows_checked + "\n" + checked + "\n" + never_and_print + "\n"
        wrapper_source += f"end M{i}\n" + footer
        wrapper_path.write_text(wrapper_source)
        shards.append(module)
        certificate_shards.append({"module": module, "base": base_module, "rows": row_modules})
    wrapper = "".join(f"import {module}\n" for module in shards)
    wrapper += "".join(f"#print axioms {ns}.M{i}.never\n" for i in ids)
    path.write_text(wrapper)
    return {"bank": name, "certificates": ids, "shards": shards,
            "certificate_shards": certificate_shards}

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("generated", type=Path)
    ap.add_argument("banks", help="comma-separated full generated bank module names")
    args = ap.parse_args()
    root = args.generated.resolve()
    original = root / "SHA256SUMS.original"
    sums = root / "SHA256SUMS"
    receipt = root / "split-bank-receipt.json"
    if original.exists() or receipt.exists():
        raise ValueError("already transformed source inventory; start with original preparation artifact")
    banks = args.banks.split(",")
    if not banks or len(set(banks)) != len(banks) or not all(BANK.fullmatch(x) for x in banks):
        raise ValueError("invalid/duplicate bank list")
    subprocess.run(["sha256sum", "-c", "SHA256SUMS", "--quiet"], cwd=root, check=True)
    old_hash = digest(sums)
    original.write_bytes(sums.read_bytes())
    results = [split_bank(root, name) for name in sorted(banks)]
    receipt.write_text(json.dumps({"original_inventory_sha256": old_hash,
                                   "banks": results}, indent=2, sort_keys=True) + "\n")
    paths = sorted(p for p in root.rglob("*") if p.is_file() and p != sums)
    sums.write_text("".join(f"{digest(p)}  ./{p.relative_to(root).as_posix()}\n" for p in paths))
    subprocess.run(["sha256sum", "-c", "SHA256SUMS", "--quiet"], cwd=root, check=True)
    print(json.dumps({"derived_inventory_sha256": digest(sums), "banks": results}), flush=True)

if __name__ == "__main__":
    main()
