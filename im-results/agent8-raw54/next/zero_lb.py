#!/usr/bin/env python3
"""Deterministic Raw54 E1=0LB first-hole census and FAR-CEGIS accounting."""
import argparse, hashlib, json, math, shutil, subprocess, sys
from collections import Counter
from pathlib import Path

TABLE = "1RB---_1RC---_0RD---_1LD0LE_---0LB_------"
EXPECTED_OPEN = 2576
SHARDS = 12


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read_lines(path):
    return [x.strip() for x in Path(path).read_text().splitlines() if x.strip()]


def prepare(args):
    d, w = Path(args.dossier).resolve(), Path(args.work).resolve()
    w.mkdir(parents=True, exist_ok=True)
    source, bank = d / "oneRD_pruned_far.cpp", d / "oneRD_leancert_bank.txt"
    exe = w / "oneRD_pruned_far"
    subprocess.run(["g++", "-O3", "-std=c++17", str(source), "-o", str(exe)], check=True)
    with (w / "census.log").open("w") as log:
        subprocess.run([str(exe), TABLE, str(bank)], cwd=w, stdout=log, stderr=subprocess.STDOUT, check=True)
    rows = read_lines(w / "open.txt")
    if len(rows) != EXPECTED_OPEN or len(set(rows)) != len(rows):
        raise RuntimeError(f"expected {EXPECTED_OPEN} unique residuals, got {len(rows)}")
    if any(len(x.replace("_", "")) != 36 for x in rows):
        raise RuntimeError("malformed partial table in census")
    shutil.copy2(bank, w / bank.name)
    size = math.ceil(len(rows) / SHARDS)
    parts = []
    for i in range(SHARDS):
        p = w / f"shard-{i:02d}.txt"
        subset = rows[i * size:(i + 1) * size]
        p.write_text("".join(x + "\n" for x in subset))
        parts.append({"index": i, "path": p.name, "count": len(subset), "sha256": digest(p)})
    manifest = {
        "parent_table": TABLE, "open_count": len(rows), "open_sha256": digest(w / "open.txt"),
        "tree_sha256": digest(w / "tree.json"), "census_source_sha256": digest(source),
        "bank_sha256": digest(bank), "shards": parts,
    }
    (w / "manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    exe.unlink()
    print(json.dumps(manifest, sort_keys=True))


def summarize(args):
    inp, hits, out = Path(args.shard), Path(args.hits), Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    source = read_lines(inp)
    rows = [x for x in hits.read_text().splitlines() if x.strip()]
    tables = [x.split("\t", 1)[0] for x in rows]
    if len(set(tables)) != len(tables) or not set(tables) <= set(source):
        raise RuntimeError("duplicate or out-of-shard CEGIS result")
    missing = [x for x in source if x not in set(tables)]
    (out / "hits.tsv").write_text("".join(x + "\n" for x in rows))
    (out / "unresolved.txt").write_text("".join(x + "\n" for x in missing))
    src, dims, models = Counter(), Counter(), 0
    for row in rows:
        c = row.split("\t")
        if len(c) < 6:
            raise RuntimeError(f"malformed CEGIS row: {row}")
        src[c[4]] += 1
        dims[c[2]] += 1
        models += int(c[5])
    result = {
        "shard_index": args.shard_index, "input_count": len(source), "found_count": len(rows),
        "unresolved_count": len(missing), "input_sha256": digest(inp),
        "hits_sha256": digest(out / "hits.tsv"), "unresolved_sha256": digest(out / "unresolved.txt"),
        "source_counts": dict(sorted(src.items())), "dimension_counts": dict(sorted(dims.items())),
        "sat_models": models, "max_dim": args.max_dim, "seconds_per_dim": args.seconds_per_dim,
    }
    (out / "summary.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, sort_keys=True))


def merge(args):
    census, root, out = Path(args.census), Path(args.shards), Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((census / "manifest.json").read_text())
    if digest(census / "open.txt") != manifest["open_sha256"]:
        raise RuntimeError("frozen open roster hash mismatch")
    if digest(census / "tree.json") != manifest["tree_sha256"]:
        raise RuntimeError("first-hole tree hash mismatch")
    if digest(census / "oneRD_leancert_bank.txt") != manifest["bank_sha256"]:
        raise RuntimeError("169-DFA bank hash mismatch")
    source = read_lines(census / "open.txt")
    expected = {x["index"]: x for x in manifest["shards"]}
    summaries = sorted(root.rglob("summary.json"))
    if len(summaries) != SHARDS:
        raise RuntimeError(f"expected {SHARDS} shard summaries, found {len(summaries)}")
    all_inputs, all_hits, indices = set(), {}, set()
    shard_reports = []
    for sp in summaries:
        s = json.loads(sp.read_text())
        i = int(s["shard_index"])
        if i in indices or i not in expected:
            raise RuntimeError(f"duplicate or unknown shard {i}")
        indices.add(i)
        spec = expected[i]
        inp = census / spec["path"]
        if s["input_sha256"] != spec["sha256"] or digest(inp) != spec["sha256"]:
            raise RuntimeError(f"shard {i} input hash mismatch")
        if s["input_count"] != spec["count"]:
            raise RuntimeError(f"shard {i} input count mismatch")
        shard_rows = read_lines(inp)
        if all_inputs.intersection(shard_rows):
            raise RuntimeError(f"overlapping input shards at {i}")
        all_inputs.update(shard_rows)
        hp, up = sp.parent / "hits.tsv", sp.parent / "unresolved.txt"
        if digest(hp) != s["hits_sha256"] or digest(up) != s["unresolved_sha256"]:
            raise RuntimeError(f"shard {i} output hash mismatch")
        hit_rows = [x for x in hp.read_text().splitlines() if x.strip()]
        misses = read_lines(up)
        tables = [x.split("\t", 1)[0] for x in hit_rows]
        if len(tables) != s["found_count"] or len(misses) != s["unresolved_count"]:
            raise RuntimeError(f"shard {i} output count mismatch")
        if len(set(tables)) != len(tables) or len(set(misses)) != len(misses):
            raise RuntimeError(f"duplicate shard {i} rows")
        if not set(tables) <= set(shard_rows) or set(tables) & set(misses):
            raise RuntimeError(f"invalid shard {i} hit/miss partition")
        if set(tables) | set(misses) != set(shard_rows):
            raise RuntimeError(f"incomplete shard {i} partition")
        for table, row in zip(tables, hit_rows):
            if table in all_hits:
                raise RuntimeError(f"duplicate hit across shards: {table}")
            all_hits[table] = row
        shard_reports.append(s)
    if indices != set(expected) or all_inputs != set(source):
        raise RuntimeError("shards do not exactly partition the frozen census")
    configs = {(x["max_dim"], x["seconds_per_dim"]) for x in shard_reports}
    if len(configs) != 1:
        raise RuntimeError("CEGIS search configurations differ across shards")
    max_dim, seconds_per_dim = next(iter(configs))
    hits = [all_hits[x] for x in source if x in all_hits]
    missing = [x for x in source if x not in all_hits]
    (out / "hits.tsv").write_text("".join(x + "\n" for x in hits))
    (out / "unresolved.txt").write_text("".join(x + "\n" for x in missing))
    src, dims = Counter(), Counter()
    for row in hits:
        c = row.split("\t")
        src[c[4]] += 1
        dims[c[2]] += 1
    result = {
        "parent_table": TABLE, "census_count": len(source), "found_count": len(hits),
        "unresolved_count": len(missing), "census_sha256": manifest["open_sha256"],
        "hits_sha256": digest(out / "hits.tsv"), "unresolved_sha256": digest(out / "unresolved.txt"),
        "tree_sha256": manifest["tree_sha256"], "bank_sha256": manifest["bank_sha256"],
        "sat_models": sum(x["sat_models"] for x in shard_reports),
        "source_counts": dict(sorted(src.items())), "dimension_counts": dict(sorted(dims.items())),
        "max_dim": max_dim, "seconds_per_dim": seconds_per_dim,
        "shards": shard_reports, "complete_residual_bank": not missing and len(hits) == len(source),
    }
    (out / "summary.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "shards"}, sort_keys=True))


def partial_key(table):
    s = table.replace("_", "")
    if len(s) != 36:
        raise RuntimeError(f"malformed key {table}")
    values = []
    for i in range(0, 36, 3):
        t = s[i:i + 3]
        v = 24 if t == "---" else 12 * int(t[0]) + 6 * (t[1] == "R") + ord(t[2]) - 65
        values.append("none" if v == 24 else
                      f"some (some ⟨{str(v >= 12).lower()},{str(v % 12 >= 6).lower()},{v % 6}⟩)")
    return "fromKey [" + ",".join(values) + "]"


def aggregate(args):
    census, summary = Path(args.census), json.loads(Path(args.summary).read_text())
    generated, output = Path(args.generated), Path(args.output)
    modules = sorted(p.stem for p in generated.glob("Raw54ZeroLBCegis*.lean"))
    rows = read_lines(census / "open.txt")
    imports = ["import Raw54OneRDGraft", "import Raw54SortedKeys"] + [f"import {m}" for m in modules]
    joined = " ++ ".join(f"{m}.keys" for m in modules) if modules else "[]"
    if modules:
        proof = ("by\n  unfold joinedKeys\n  repeat apply appendCovered\n  all_goals first | " +
                 " | ".join(f"exact {m}.covered B" for m in modules) +
                 " | exact emptyCovered B\n")
    else:
        proof = "by\n  exact emptyCovered B\n"
    text = "".join(f"import {m}\n" for m in imports)
    text += """set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
namespace BB6.Agent8Raw54.ZeroLBResidualBank
open BB6Coverage BB6.Agent8Raw54.OneRDGraft BB6.Agent8Raw54.SortedKeys
"""
    text += f"def joinedKeys : List (List (Option Transition)) := {joined}\n"
    text += "theorem joinedCovered (B : Nat) : CoveredKeys B joinedKeys := " + proof
    text += "#print axioms joinedCovered\n"
    if summary["complete_residual_bank"]:
        literal = ",\n".join("  key (" + partial_key(x) + ")" for x in rows)
        text += "def keys : List (List (Option Transition)) := [\n" + literal + "]\n"
        text += "theorem exactRoster : sortedCodes keys = sortedCodes joinedKeys := by decide +kernel\n"
        text += "theorem count : keys.length = 2576 := by decide +kernel\n"
        text += "theorem covered (B : Nat) : CoveredKeys B keys := sortedKeysCovered exactRoster (joinedCovered B)\n"
        text += "#print axioms exactRoster\n#print axioms covered\n"
    text += "end BB6.Agent8Raw54.ZeroLBResidualBank\n"
    output.write_text(text)
    print(json.dumps({"module_count": len(modules), "found_count": summary["found_count"],
                      "unresolved_count": summary["unresolved_count"],
                      "complete_residual_bank": summary["complete_residual_bank"]}, sort_keys=True))



def branch(args):
    dossier = Path(args.dossier).resolve()
    sys.path.insert(0, str(dossier))
    import Raw54ChoiceBranchGen as generator
    from Raw54OneRDFARBankGen import codes

    def load_zero_lb_cut(tree_path, path):
        tree = json.loads(Path(tree_path).read_text())
        parent = codes(TABLE)
        for move in path:
            if tree[0] != "split":
                raise RuntimeError("requested path descends through a non-split leaf")
            parent[tree[2]] = move
            tree = tree[3][move]
        return tree, parent

    generator.load_cut = load_zero_lb_cut
    out = Path(args.out).resolve()
    generator.emit(Path(args.tree).resolve(), Path(args.bank).resolve(), [],
                   out, args.max_nodes, args.greedy_dim)
    closed = out / "Raw54ChoiceBranchClosed.lean"
    source = closed.read_text()
    source = source.replace("Raw54ResidualLedger", "Raw54ZeroLBResidualBank")
    source = source.replace("ResidualLedger", "ZeroLBResidualBank")
    source = source.replace("WeightedBound 100000", "WeightedBound 39447")
    source = source.replace("ZeroLBResidualBank.covered)", "ZeroLBResidualBank.covered 39447)")
    closed.write_text(source)
    print(json.dumps({"root_module": "Raw54ChoiceBranch", "closed_module": str(closed),
                      "parent_table": TABLE}, sort_keys=True))


def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("prepare")
    p.add_argument("--dossier", required=True); p.add_argument("--work", required=True); p.set_defaults(fn=prepare)
    p = sub.add_parser("summarize")
    p.add_argument("--shard", required=True); p.add_argument("--hits", required=True)
    p.add_argument("--out", required=True); p.add_argument("--shard-index", type=int, required=True)
    p.add_argument("--max-dim", type=int, required=True); p.add_argument("--seconds-per-dim", type=float, required=True); p.set_defaults(fn=summarize)
    p = sub.add_parser("merge")
    p.add_argument("--census", required=True); p.add_argument("--shards", required=True)
    p.add_argument("--out", required=True); p.set_defaults(fn=merge)
    p = sub.add_parser("aggregate")
    p.add_argument("--census", required=True); p.add_argument("--summary", required=True)
    p.add_argument("--generated", required=True); p.add_argument("--output", required=True); p.set_defaults(fn=aggregate)
    p = sub.add_parser("branch")
    p.add_argument("--tree", required=True); p.add_argument("--bank", required=True)
    p.add_argument("--dossier", required=True); p.add_argument("--out", required=True)
    p.add_argument("--max-nodes", type=int, default=2500); p.add_argument("--greedy-dim", type=int, default=7)
    p.set_defaults(fn=branch)
    args = parser.parse_args()
    args.fn(args)


if __name__ == "__main__":
    main()
