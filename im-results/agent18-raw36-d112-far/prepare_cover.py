#!/usr/bin/env python3
"""Regenerate the exact D112 proof bank and 14-child Cover source from pinned inputs."""
import argparse
import gzip
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PARENT = "1RB---_1RC---_0RD---_0LD1LA_------_------"

def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def run(args):
    print("+", " ".join(map(str, args)), flush=True)
    subprocess.run(list(map(str, args)), check=True)

def codes_to_table(codes):
    # FAR.fromCodes uses code = 4*nextState + 2*write + directionBit.
    def one(v):
        if v == 24:
            return "---"
        q = v // 4
        write = (v // 2) % 2
        direction = "R" if v % 2 else "L"
        return str(write) + direction + chr(65 + q)
    return "_".join("".join(one(v) for v in codes[i:i+2]) for i in range(0, 12, 2))

def load_rows(path):
    rows = []
    for line in Path(path).read_text().splitlines():
        if line.strip():
            table, value = line.split("\t", 1)
            rows.append((table, json.loads(value)))
    return rows

def canonical_table(table):
    raw = table.replace("_", "")
    if not re.fullmatch(r"(?:---|[01][LR][A-F]){12}", raw):
        raise ValueError(f"invalid literal table {table!r}")
    return "_".join(raw[i:i+6] for i in range(0, 36, 6))

def add_mapping(dst, src, label):
    for table, (module, namespace) in src.items():
        table = canonical_table(table)
        if table in dst:
            raise ValueError(f"duplicate proof mapping for {table} ({label})")
        dst[table] = {"kind": "proven", "module": module, "namespace": namespace}

def source_cycles():
    source = (HERE / "Raw36D112LateCycle.lean").read_text()
    pat = re.compile(
        r"namespace M(\d+)\s+def table : PartialMachine := FAR\.fromCodes \[([0-9, ]+)\]"
        r"\s+theorem checked : zipCycle table (\d+) (\d+) (true|false) \((-?\d+)\) = true",
        re.S,
    )
    out = {}
    for m in pat.finditer(source):
        idx, raw, entry, period, right, boundary = m.groups()
        table = codes_to_table([int(x.strip()) for x in raw.split(",")])
        out[table] = {
            "kind": "cycle", "entry": int(entry), "period": int(period),
            "right": right == "true", "boundary": int(boundary),
        }
    if len(out) != 4:
        raise ValueError(f"expected 4 exact late-cycle sources, found {len(out)}")
    return out

def source_lasts():
    out = {}
    pat = re.compile(
        r"namespace M(\d+)\s+def p : PartialMachine := FAR\.fromCodes \[([0-9, ]+)\]"
        r".*?theorem checked : zipCheck 2600 p \(\.last (\d+) \((\d+),(true|false)\)\) = true",
        re.S,
    )
    for path in sorted(HERE.glob("Raw36D112Last*.lean")):
        for m in pat.finditer(path.read_text()):
            idx, raw, step, state, bit = m.groups()
            table = codes_to_table([int(x.strip()) for x in raw.split(",")])
            out[table] = {
                "kind": "last", "step": int(step),
                "slot": 2 * int(state) + int(bit == "true"),
            }
    if len(out) != 24:
        raise ValueError(f"expected 24 exact last-hole sources, found {len(out)}")
    return out

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--census", type=Path, required=True)
    ap.add_argument("--reuse-found", type=Path, required=True)
    ap.add_argument("--structured-seeds", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--work", type=Path, required=True)
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    a.work.mkdir(parents=True, exist_ok=True)
    far_work = a.work / "far"
    struct_work = a.work / "structured"
    far_work.mkdir(exist_ok=True)
    struct_work.mkdir(exist_ok=True)

    scanner = a.work / "seed_reuse"
    mutator = a.work / "mutate_seeds"
    run(["g++", "-std=c++17", "-O3", str(HERE / "seed_reuse.cpp"), "-o", scanner])
    run([sys.executable, HERE / "derive.py", "--census", a.census,
         "--reuse-found", a.reuse_found, "--scanner", scanner, "--out", far_work])
    run([sys.executable, HERE / "reuse_structured.py", "--census", a.census,
         "--far-found", far_work / "found.tsv",
         "--structured-seeds", a.structured_seeds, "--out", struct_work])

    run(["g++", "-std=c++17", "-O3", str(HERE / "mutate_seeds.cpp"), "-o", mutator])
    mutated = far_work / "mutated.tsv"
    run([mutator, struct_work / "remaining153.txt", far_work / "seeds.txt", mutated])
    mutation_rows = [line.split("\t") for line in mutated.read_text().splitlines() if line.strip()]
    if len(mutation_rows) != 31 or len({r[0] for r in mutation_rows}) != 31:
        raise ValueError(f"mutation shell is not 31 unique tables: {len(mutation_rows)}")

    far_rows = [line.split("\t") for line in (far_work / "found.tsv").read_text().splitlines() if line.strip()]
    all_far_rows = sorted(far_rows + mutation_rows, key=lambda row: row[0])
    if len(all_far_rows) != 2376 or len({r[0] for r in all_far_rows}) != 2376:
        raise ValueError(f"expected 2376 disjoint FAR keys, found {len(all_far_rows)}")
    all_far = far_work / "all_far.tsv"
    all_far.write_text("".join(f"{t}\t{code}\n" for t, code in all_far_rows))
    far_map = {canonical_table(t): code for t, code in all_far_rows}
    if len(far_map) != 2376:
        raise ValueError("FAR keys collide after canonical formatting")
    rem153 = {canonical_table(t) for t in (struct_work / "remaining153.txt").read_text().splitlines()}
    mutant_keys = {canonical_table(t) for t, _ in mutation_rows}
    if not mutant_keys <= rem153:
        raise ValueError("FAR mutation keys are outside the exact 153 complement")
    remaining122 = "".join(t + "\n" for t in sorted(rem153 - mutant_keys))
    if hashlib.sha256(remaining122.encode()).hexdigest() != "eca0fc8bd3a486f45cbbef0445dbd4f491d3117712b5400523c674bc4a07a273":
        raise ValueError("FAR mutation shell does not reproduce the authenticated 122 complement")

    sys.path.insert(0, str(HERE.parent / "agent7-raw36-b1le"))
    from stack_candidates import generate as generate_stack_raw

    # stack_candidates.emit indexes the 36-character flat table directly.
    # The canonical search and all preserved recipes use underscore separators.
    # Normalize the input before emitting; add_mapping restores the canonical key.
    def generate_stack(rows, *args, **kwargs):
        return generate_stack_raw(
            [(canonical_table(t).replace("_", ""), v) for t, v in rows],
            *args, **kwargs)

    proof_map = {}
    structured = json.loads((struct_work / "structured27.json").read_text())
    add_mapping(proof_map, generate_stack(
        structured, a.out, stem="Raw36D112Struct",
        ns="BB6.Agent18Raw36D112Struct"), "structured27")

    extras = [
        ("generic_extra3.tsv", "Raw36D112StructExtra3", "BB6.Agent18Raw36D112StructExtra"),
        ("periodic_extra6.tsv", "Raw36D112Periodic6", "BB6.Agent18Raw36D112Periodic6"),
        ("period4_extra12.tsv", "Raw36D112Periodic4Extra12", "BB6.Agent18Raw36D112Periodic4Extra"),
        ("period5_extra3.tsv", "Raw36D112Periodic5Extra3", "BB6.Agent18Raw36D112Periodic5Extra"),
    ]
    for filename, stem, namespace in extras:
        add_mapping(proof_map, generate_stack(
            load_rows(HERE / filename), a.out, stem=stem, ns=namespace), filename)

    sys.path.insert(0, str(HERE))
    import emit_trace_learn
    learned = json.loads(emit_trace_learn.load(
        "learned.json", "0da94c68329f654db1b5c0195a670c2ee58031ef716e23dba5667a432c14521a"))
    old = emit_trace_learn.load(
        "remaining74.txt", "d60bcc1439f1a933e2fbbf5677c3771eb834ab8a53e297f8d4985f7afc601340").decode().splitlines()
    new = emit_trace_learn.load(
        "remaining48.txt", "e5d19697d18d57280ff8547f3191caa7216f58de9a80742062e13aaa6b41e80a").decode().splitlines()
    if len(learned) != 22 or len(old) != 74 or len(new) != 48:
        raise ValueError("trace-learning fixture cardinalities changed")
    if not all(isinstance(i, int) and 0 <= i < len(old) and old[i] == table
               for i, table, *_ in learned):
        raise ValueError("trace-learned roster no longer matches the authenticated 74")
    cycles = source_cycles()
    if set(cycles) != {old[i] for i in [22, 71, 72, 73]}:
        raise ValueError("the four cycle certificates no longer match the exact 74 roster")
    if set(old) - {row[1] for row in learned} - set(cycles) != set(new):
        raise ValueError("trace/cycle residual is not the exact 48-machine periodic roster")
    trace_map = emit_trace_learn.generate(learned, a.out)
    if len(trace_map) != 22:
        raise ValueError(f"expected 22 trace proofs, found {len(trace_map)}")
    add_mapping(proof_map, trace_map, "trace-learned")

    import emit_periodic
    periodic_map = emit_periodic.main(a.out)
    if len(periodic_map) != 48:
        raise ValueError(f"expected 48 periodic/block proofs, found {len(periodic_map)}")
    add_mapping(proof_map, periodic_map, "periodic/block")

    lasts = source_lasts()
    if set(cycles) & set(lasts):
        raise ValueError("cycle and last-hole rosters overlap")
    evidence = dict(cycles)
    evidence.update(lasts)
    if any(table in proof_map for table in evidence):
        raise ValueError("cycle/last table overlaps another proof family")
    if len(proof_map) != 1437:
        raise ValueError(f"expected 1437 proven tables, found {len(proof_map)}")

    proofs = dict(proof_map)
    proofs.update(evidence)
    # Check disjointness after canonicalization before expensive audit rendering.
    data = json.loads(gzip.decompress(a.census.read_bytes()))
    open_keys = {canonical_table(t) for t in data["opens"]}
    if set(far_map) & set(proofs) or set(far_map) | set(proofs) != open_keys:
        raise ValueError("exact canonical OPEN keys are not a disjoint full partition")
    far_json = a.work / "far.json"
    proofs_json = a.work / "proofs.json"
    far_json.write_text(json.dumps(far_map, sort_keys=True, separators=(",", ":")) + "\n")
    proofs_json.write_text(json.dumps(proofs, sort_keys=True, separators=(",", ":")) + "\n")

    sys.path.insert(0, str(HERE))
    from generate_d112 import generate
    generate(a.census, far_json, proofs_json, a.out)

    data = json.loads(gzip.decompress(a.census.read_bytes()))
    open_keys = {t.replace("_", "") for t in data["opens"]}
    covered = ({t.replace("_", "") for t in far_map}
               | {t.replace("_", "") for t in proofs})
    if covered != open_keys or len(open_keys) != 3841:
        raise ValueError(f"exact-key coverage mismatch: open={len(open_keys)} covered={len(covered)}")

    repro = a.out / "reproducibility"
    repro.mkdir(exist_ok=True)
    for src, name in [
        (a.census, "direct12.json.gz"),
        (a.reuse_found, "d110-found.tsv"),
        (a.structured_seeds, "d110-structured.json"),
        (far_work / "found.tsv", "far-found.tsv"),
        (mutated, "far-mutated.tsv"),
        (all_far, "all-far.tsv"),
        (struct_work / "structured27.json", "structured27.json"),
        (struct_work / "remaining153.txt", "remaining153.txt"),
        (far_work / "seeds.txt", "far-seeds.txt"),
        (far_work / "summary.json", "far-summary.json"),
        (struct_work / "summary.json", "structured-summary.json"),
        (far_json, "far.json"),
        (proofs_json, "proofs.json"),
    ]:
        shutil.copy2(src, repro / name)

    summary = {
        "parent": PARENT, "weighted_bound": 2600, "canonical_open": 3841,
        "far_seed_reuse": 2345, "far_mutations": 31, "far_total": 2376,
        "structured": 1343, "generic_and_periodic": 24,
        "trace_learned": 22, "periodic_block": 48, "late_cycles": 4,
        "last_hole": 24, "proven_theorems": len(proof_map),
        "exact_open_key_union": len(covered),
        "census_sha256": sha(a.census),
        "far_mutation_sha256": sha(mutated),
        "far_combined_sha256": sha(all_far),
        "structured_sha256": sha(struct_work / "structured27.json"),
        "status": "generated exact source tree; Lean kernel and axiom gate still required",
    }
    (repro / "summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(json.dumps(summary, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
