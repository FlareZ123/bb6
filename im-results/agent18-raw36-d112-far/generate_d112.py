#!/usr/bin/env python3
"""Generate the 14 exact D112 first-query child audits and the parent Cover join."""
import argparse
import gzip
import json
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "agent29-raw36"))
from generate_four_hole import slot, move, refine, parse
from generate_b1 import farterm, size

MOVES = [w + d + q for w, d, q in product("01", "LR", "ABCDEF")]
PARENT = "1RB---_1RC---_0RD---_0LD1LA_------_------"
CUT = 4
BRANCHES = [0, 1, 4, 7, 8, 9, 10, 12, 13, 14, 16, 19, 20, 22]

def header(namespace):
    return f"""set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {namespace}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent29CanonicalFast BB6.Agent29FastZipWeight BB6.Agent19CanonicalPartial
open BB6.Agent47CanonicalFrontier
"""

def generate(census_path, far_path, proofs_path, out):
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    data = json.loads(gzip.decompress(Path(census_path).read_bytes()))
    far_raw = json.loads(Path(far_path).read_text())
    proof_raw = json.loads(Path(proofs_path).read_text())
    assert data["parent"] == PARENT and data["cut"] == CUT
    assert len(data["opens"]) == 3841
    tag, step, root_slot, kids = data["tree"]
    assert tag == "split" and root_slot == 1 and len(kids) == 24

    far = {parse(k): v for k, v in far_raw.items()}
    evidence = {parse(k): v for k, v in proof_raw.items()}
    opens = {parse(t) for t in data["opens"]}
    kinds = {
        kind: sum(1 for v in proof_raw.values() if v["kind"] == kind)
        for kind in ("proven", "cycle", "last")
    }
    if (set(far) | set(evidence)) != opens or (set(far) & set(evidence)):
        raise ValueError("proof bank does not exactly partition the canonical OPEN roster")
    if len(far) != 2376 or kinds != {"proven": 1437, "cycle": 4, "last": 24}:
        raise ValueError(f"wrong source-family cardinalities: far={len(far)} kinds={kinds}")

    used = set()
    def render(p, cut, node):
        tag, *xs = node
        if tag == "skip":
            raise AssertionError("unexpected retained skip")
        if tag == "cycle":
            entry, period, right, boundary = xs
            return f".cycle {entry} {period} {str(right).lower()} ({boundary})"
        if tag == "last":
            n, s = xs
            return f".last {n} {slot(s)}"
        if tag == "far":
            return farterm(p, xs[0])
        if tag == "open":
            key = p
            assert key == parse(xs[0]) and key not in used
            used.add(key)
            if key in far:
                return farterm(p, far[key])
            item = evidence[key]
            if item["kind"] == "proven":
                return f'.proven {item["namespace"]}.table {item["namespace"]}.never'
            if item["kind"] == "cycle":
                return f'.cycle {item["entry"]} {item["period"]} {str(item["right"]).lower()} ({item["boundary"]})'
            if item["kind"] == "last":
                return f'.last {item["step"]} {slot(item["slot"])}'
            raise ValueError(item)
        assert tag == "split"
        n, s, children = xs
        assert len(children) == 24 and p[s] == "---" and s // 2 < cut
        terms = []
        for j, (mv, child) in enumerate(zip(MOVES, children)):
            if j % 6 > cut:
                assert child == ["skip"]
                terms.append(".last 0 (0,false)")
            else:
                terms.append(render(refine(p, s, mv), max(cut, j % 6 + 1), child))
        return f'.split {n} {slot(s)} (byMove [\n' + ",\n".join(terms) + "\n])"

    base_ns = "BB6.Agent18Raw36D112"
    base = f"""import Raw36D112InitialCut
import CanonicalFastAudit
import Raw36Cut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {base_ns}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent47CanonicalFrontier BB6.Agent29Raw36
abbrev d112Child (mv : Move) : PartialMachine :=
  refine BB6.Agent18.d112parent (0,true) (some mv)
theorem d112Child_root (mv : Move) :
    d112Child mv initialSlot = some (some ⟨true,true,1⟩) :=
  refine_preserves_firstOne BB6.Agent18.d112parent (0,true) (some mv) (by decide) (by decide)
theorem d112Child_nohalt (mv : Move) :
    weightedTNFNoAssignedHalt (d112Child mv) :=
  weightedTNFNoAssignedHalt_refine _ _ _ (BB6.Agent18CanonicalJoin.fromCodes_nohalt _)
end {base_ns}
"""
    (out / "Raw36D112CoverBase.lean").write_text(base)

    for i in BRANCHES:
        branch = kids[i]
        namespace = f"BB6.Agent18Raw36D112Kid{i:02d}"
        child_expr = f"({base_ns}.d112Child {move(MOVES[i])})"
        child_table = refine(parse(PARENT), root_slot, MOVES[i])
        child_cut = max(CUT, i % 6 + 1)
        name = f"kid{i:02d}"
        body = []
        imports = set()
        counter = 0

        def emit(p, cut, node, pexpr, local_name=None):
            nonlocal counter
            if local_name is None:
                counter += 1
                local_name = f"{name}_part{counter}"
            if size(node) <= 300:
                body.append(
                    f"def {local_name} : Audit := {render(p, cut, node)}\n"
                    f"theorem {local_name}_checked : BB6.Agent29CanonicalFast.check 2600 {pexpr} {cut} {local_name} = true := "
                    f"by rw [← BB6.Agent29CanonicalPrefix.prefixCheck_eq]; rfl\n"
                )
                return local_name
            assert node[0] == "split"
            _, n, s, children = node
            assert len(children) == 24 and p[s] == "---" and s // 2 < cut
            terms = []
            checks = []
            for j, (mv, child) in enumerate(zip(MOVES, children)):
                if j % 6 > cut:
                    assert child == ["skip"]
                    terms.append("(.last 0 (0,false))")
                    checks.append("(by rfl)")
                else:
                    child_expr2 = f"(refine {pexpr} {slot(s)} (some {move(mv)}))"
                    child_name = emit(
                        refine(p, s, mv), max(cut, j % 6 + 1), child,
                        child_expr2,
                    )
                    terms.append(child_name)
                    checks.append(child_name + "_checked")
            xs = "[" + ",".join(terms) + "]"
            body.append(
                f"def {local_name} : Audit := .split {n} {slot(s)} (byMove {xs})\n"
                f"theorem {local_name}_checked : BB6.Agent29CanonicalFast.check 2600 {pexpr} {cut} {local_name} = true :=\n"
                f"  split24 2600 {pexpr} {cut} {n} {slot(s)} {xs} (by rfl)\n    "
                + "\n    ".join(checks) + "\n"
            )
            return local_name

        emit(child_table, child_cut, branch, child_expr, name)
        mv = move(MOVES[i])
        body.append(
            f"theorem {name}_bound : ∀ m, compatible {child_expr} m → WeightedBound 2600 m :=\n"
            f"  BB6.Agent29CanonicalFast.bound 2600 {child_expr} {child_cut} {name} (by decide)\n"
            f"    (supportOK_sound _ _ (by decide)) ({base_ns}.d112Child_root {mv})\n"
            f"    ({base_ns}.d112Child_nohalt {mv}) {name}_checked\n"
            f"theorem {name}_cover : Cover (WeightedBound 2600) {child_expr} :=\n"
            f"  Cover.leaf {child_expr} {name}_bound\n#print axioms {name}_bound\n"
        )

        branch_keys = set()
        def collect(p, node, cut):
            tag, *xs = node
            if tag == "open":
                branch_keys.add(p)
            elif tag == "split":
                _, s, children = xs
                for j, (mv2, child) in enumerate(zip(MOVES, children)):
                    if j % 6 <= cut:
                        collect(refine(p, s, mv2), child, max(cut, j % 6 + 1))
        collect(child_table, branch, child_cut)
        for key in branch_keys:
            item = evidence.get(key)
            if item and item["kind"] == "proven":
                imports.add(item["module"])
        import_lines = "".join(f"import {m}\n" for m in sorted(imports))
        (out / f"Raw36D112Kid{i:02d}.lean").write_text(
            f"import Raw36D112CoverBase\n{import_lines}" +
            header(namespace) + "\n".join(body) + f"\nend {namespace}\n"
        )
        print(f"generated {name}: nodes={size(branch)} proof_modules={len(imports)}", flush=True)

    rendered = set()
    def scan(p, node, cut):
        tag, *xs = node
        if tag == "open":
            rendered.add(p)
        elif tag == "split":
            _, s, children = xs
            for j, (mv2, child) in enumerate(zip(MOVES, children)):
                if j % 6 <= cut:
                    scan(refine(p, s, mv2), child, max(cut, j % 6 + 1))
    for i in range(24):
        if i % 6 <= CUT:
            scan(refine(parse(PARENT), root_slot, MOVES[i]), kids[i], max(CUT, i % 6 + 1))
    if rendered != opens or used != opens:
        raise ValueError(f"tree traversal open-key mismatch: rendered={len(rendered)} used={len(used)} expected={len(opens)}")

    root_ns = "BB6.Agent18"
    root_lines = [
        "import Raw36D112CoverBase",
        *[f"import Raw36D112Kid{i:02d}" for i in BRANCHES],
        "open BB6Coverage",
        f"namespace {root_ns}",
        "theorem d112_full_cover : Cover (WeightedBound 2600) d112parent :=",
        "  d112_cut",
    ]
    root_lines += [f"    BB6.Agent18Raw36D112Kid{i:02d}.kid{i:02d}_cover" for i in BRANCHES]
    root_lines += ["#print axioms d112_full_cover", f"end {root_ns}"]
    (out / "Raw36D112Cover.lean").write_text("\n".join(root_lines) + "\n")
    (out / "tree-summary.json").write_text(json.dumps({
        "parent": PARENT, "cut": CUT, "open": len(opens),
        "branches": BRANCHES, "rendered": len(rendered), "far": len(far),
        "proven": kinds["proven"], "cycle": kinds["cycle"], "last": kinds["last"],
        "weighted_bound": 2600,
    }, indent=2, sort_keys=True) + "\n")
    print("generated complete D112 parent Cover source", flush=True)

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--census", type=Path, required=True)
    ap.add_argument("--far", type=Path, required=True)
    ap.add_argument("--proofs", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    generate(args.census, args.far, args.proofs, args.out)
