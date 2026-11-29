#!/usr/bin/env python3
"""Generate source-checked Box27SliceCore bounded targets for Raw19 residual tables."""
from __future__ import annotations
import json
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
AGENT49 = REPO / "im-results" / "agent49-raw10-box27"
sys.path.insert(0, str(AGENT49))
import generate_slice as gs
import generate_sixhole_child as child_gen

B = 1000
FUEL = 12
SPECS = child_gen.SPECS


class Unresolved(Exception):
    pass


class NodeBudget(Exception):
    pass


def parse_table(table: str) -> list[int]:
    table = table.replace("_", "").strip()
    if len(table) != 36:
        raise ValueError(f"expected 36-char table, got {len(table)}: {table}")
    row = []
    for i in range(12):
        token = table[3 * i : 3 * i + 3]
        if token == "---":
            row.append(-1)
            continue
        if token[0] not in "01" or token[1] not in "LR" or token[2] not in "ABCDEF":
            raise ValueError(f"bad transition token {token!r} in {table}")
        write = int(token[0])
        right = int(token[1] == "R")
        state = ord(token[2]) - ord("A")
        row.append(1 + 4 * state + 2 * write + right)
    return row


def score(row: list[int], steps: int) -> int:
    return steps + len(gs.delay(row))


def visit(row: list[int], stats: Counter, budget: int, depth: int = 0):
    stats["nodes"] += 1
    if stats["nodes"] > budget:
        raise NodeBudget()
    stats["max_depth"] = max(stats["max_depth"], depth)

    result = gs.simulate(row, 120)
    if result[0] == "timeout":
        for spec in SPECS:
            cert = gs.learn(row, spec, limit=5000)
            if cert is not None:
                stats["automata"] += 1
                return ["far", cert]
        result = gs.simulate(row, 2000)

    if result[0] == "halt":
        if score(row, result[1]) > B:
            raise Unresolved("halt exceeds weighted bound")
        stats["halt"] += 1
        return ["halt", result[1]]

    if result[0] == "cycle":
        stats["cycle"] += 1
        return ["cycle", result[1], result[2], result[3], result[4]]

    if result[0] == "hole":
        slot, steps = result[1], result[2]
        if row.count(-1) == 1 and 0 not in row:
            halted = row.copy()
            halted[slot] = 0
            if score(halted, steps) <= B:
                stats["last"] += 1
                return ["last", slot, steps]
        kids = []
        for value in range(25):
            refined = row.copy()
            refined[slot] = value
            kids.append(visit(refined, stats, budget, depth + 1))
        return ["branch", slot, kids]

    raise Unresolved("simulation horizon reached without a hole/cycle/halt")


def term(tree) -> str:
    tag, *args = tree
    if tag == "halt":
        return f".terminal (.halt {args[0]})"
    if tag == "last":
        return f".terminal (.last {args[0]} {args[1]})"
    if tag == "cycle":
        return f".terminal (.cycle {args[0]} {args[1]} {gs.boolean(args[2])} ({args[3]}))"
    if tag == "far":
        return ".automata " + gs.cert(args[0])
    slot, kids = args
    return f".branch {slot} [" + ",\\n".join(
        f"({j}, {term(kid)})" for j, kid in enumerate(kids)
    ) + "]"


def render_source_table(row: list[int], name: str) -> str:
    clauses = []
    for slot, value in enumerate(row):
        if value < 0:
            continue
        state, symbol = divmod(slot, 2)
        clauses.append(
            f"  if s=({state},{'true' if symbol else 'false'}) then some (decode {value})"
        )
    body = "\n  else ".join(clauses + ["none"])
    return f"def {name} : PartialMachine := fun s =>\n{body}\n"


def render_module(module: str, entries: list[dict]) -> str:
    parts = [
        "import Box27SliceCore\n",
        "set_option maxRecDepth 100000\n",
        "set_option maxHeartbeats 0\n\n",
        f"namespace BB6Generated.{module}\n",
        "open BB6Coverage BB6.Agent13BlankDelay BB6.Agent13.Box17\n",
        "open BB6.Agent49.Box27Slice\n\n",
    ]
    for e in entries:
        i = e["local_index"]
        table_name = e["source_table"]
        tree_name = f"tree_{i:03d}"
        check_name = f"checked_{i:03d}"
        safe_name = e["safe_name"]
        row = e["row"]
        tree = e["tree"]
        parts.append(render_source_table(row, table_name))
        parts.append(f"def {tree_name} : Tree := {term(tree)}\n")
        parts.append(
            f"theorem {check_name} : audit {B} {FUEL} {table_name} {tree_name} = true := by decide\n"
        )
        parts.append(
            f"theorem {safe_name} : ∀ m, compatible {table_name} m → WeightedBound {B} m :=\n"
            f"  audit_sound {B} {FUEL} {table_name} {tree_name} {check_name}\n"
            f"#print axioms {safe_name}\n\n"
        )
    parts.append(f"end BB6Generated.{module}\n")
    return "".join(parts)


def main() -> None:
    if len(sys.argv) != 7:
        raise SystemExit(
            "usage: generate_raw19_leaf_targets.py OPEN_FILE OUT_DIR BRANCH MAX_CERTIFIED MAX_ATTEMPTS NODE_BUDGET"
        )
    open_file = Path(sys.argv[1])
    out = Path(sys.argv[2])
    branch = sys.argv[3]
    max_certified = int(sys.argv[4])
    max_attempts = int(sys.argv[5])
    node_budget = int(sys.argv[6])

    tables = []
    seen = set()
    for line in open_file.read_text().splitlines():
        table = line.strip().replace("_", "")
        if len(table) != 36 or table[3:6] != branch or table in seen:
            continue
        seen.add(table)
        tables.append(table)

    generated = []
    aggregate = Counter()
    attempted = 0
    for table in tables:
        if attempted >= max_attempts or len(generated) >= max_certified:
            break
        attempted += 1
        row = parse_table(table)
        stats = Counter()
        try:
            tree = visit(row, stats, node_budget)
        except (Unresolved, NodeBudget) as ex:
            aggregate["unresolved"] += 1
            aggregate["unresolved_node_budget" if isinstance(ex, NodeBudget) else "unresolved_search"] += 1
            continue

        aggregate.update(stats)
        aggregate["certified"] += 1
        module_index = len(generated) // 50
        local_index = len(generated) % 50
        module = f"Raw19_0LaLeaves{module_index:03d}"
        source_table = f"sourceTable_{local_index:03d}"
        safe_name = f"safe_{local_index:03d}"
        generated.append({
            "table": table,
            "module": module,
            "import_module": module,
            "source_table": source_table,
            "safe": f"BB6Generated.{module}.{safe_name}",
            "local_index": local_index,
            "safe_name": safe_name,
            "row": row,
            "tree": tree,
            "nodes": gs.size(tree),
        })

    gen_dir = out / "generated"
    gen_dir.mkdir(parents=True, exist_ok=True)
    groups = {}
    for e in generated:
        groups.setdefault(e["module"], []).append(e)
    for module, entries in groups.items():
        (gen_dir / f"{module}.lean").write_text(render_module(module, entries))

    targets = [
        {k: e[k] for k in ("table", "module", "import_module", "source_table", "safe")}
        for e in generated
    ]
    (out / "targets.json").write_text(json.dumps(targets, indent=2) + "\n")
    summary = {
        "branch": branch,
        "candidate_tables": len(tables),
        "attempted": attempted,
        "certified": len(generated),
        "unresolved": aggregate["unresolved"],
        "stats": dict(aggregate),
        "max_tree_nodes": max((e["nodes"] for e in generated), default=0),
        "target_tables": [e["table"] for e in generated],
    }
    (out / "leaf_generator_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
