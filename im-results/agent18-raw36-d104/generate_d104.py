#!/usr/bin/env python3
"""Generate the 15 exact D104 first-query child audits and the parent Cover join.
Adapted from source-accepted D112 generator blob 381f67412ea045469240ebf9b6c0c4df241f1bdb.
Inputs are untrusted discovery data; every generated audit is checked by Lean.
"""
import argparse
import hashlib
import json
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "agent29-raw36"))
sys.path.insert(0, str(HERE.parent / "agent31-three-hole-tnf"))
from generate_four_hole import slot, move, refine, parse
from generate_b1 import farterm, size

MOVES = [w + d + q for w, d, q in product("01", "LR", "ABCDEF")]
PARENT = "1RB---_1RC---_0RD---_0LD0LE_------_------"
CUT = 5
BRANCHES = [1, 4, 5, 7, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 23]
ROOT_SLOT = 9
AUDIT_LIMIT = 300
REGION_LIMIT = 12000
INLINE_LIMIT = 1500

def literal(p):
    codes = [
        24 if m == "---" else 4 * (ord(m[2]) - 65) + 2 * int(m[0]) + int(m[1] == "R")
        for m in p
    ]
    return f"FAR.fromCodes {codes}"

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
    census = Path(census_path)
    far_raw = json.loads(Path(far_path).read_text())
    proof_raw = json.loads(Path(proofs_path).read_text())
    root_slot = ROOT_SLOT
    all_open = []
    def read_kid(i):
        data = json.loads((census / f"kid{i:02d}.json").read_text())
        assert parse(data["parent"]) == refine(parse(PARENT), root_slot, MOVES[i])
        assert data["stats"]["open"] == len(data["opens"])
        return data
    for i in range(24):
        kid = read_kid(i)
        if i not in BRANCHES:
            assert not kid["opens"], f"direct closed child {i} has OPENs"
        all_open.extend(kid["opens"])
        del kid
    assert len(all_open) == len(set(all_open)) == 60104
    digest = hashlib.sha256(("".join(t+"\n" for t in sorted(all_open))).encode()).hexdigest()
    assert digest == "584ea84f4f6594949996c04c132eead34de829d56a8e7ddba234385d10502630", digest

    far = {parse(k): v for k, v in far_raw.items()}
    evidence = {parse(k): v for k, v in proof_raw.items()}
    opens = {parse(t) for t in all_open}
    assert len(opens) == len(all_open)
    assert len(far) == len(far_raw) and len(evidence) == len(proof_raw)
    kinds = {
        kind: sum(1 for v in proof_raw.values() if v["kind"] == kind)
        for kind in ("proven", "cycle", "last")
    }
    if (set(far) | set(evidence)) != opens or (set(far) & set(evidence)):
        raise ValueError("proof bank does not exactly partition the canonical OPEN roster")
    if len(far) != 58657 or kinds != {"proven": 1444, "cycle": 3, "last": 0}:
        raise ValueError(f"wrong source-family cardinalities: far={len(far)} kinds={kinds}")

    used = set()
    def render(p, cut, node, imports):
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
                imports.add(item["module"])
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
                terms.append(render(refine(p, s, mv), max(cut, j % 6 + 1), child, imports))
        return f'.split {n} {slot(s)} (byMove [\n' + ",\n".join(terms) + "\n])"

    base_ns = "BB6.Agent18Raw36D104"
    base = f"""import Raw36D104Cut
import CanonicalFastAudit
import Raw36Cut
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {base_ns}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent47CanonicalFrontier BB6.Agent29Raw36
abbrev d104Child (mv : Move) : PartialMachine :=
  BB6.Agent18D104Cut.child mv
end {base_ns}
"""
    (out / "Raw36D104CoverBase.lean").write_text(base)

    generated_regions = 0

    def write_region(p, cut, node, module, final=None):
        """Emit one independent source module; large children become imported Covers.

        No large audit value is imported by a semantic parent. Small audit
        chunks still use the existing source-checked prefix checker.
        """
        nonlocal generated_regions
        generated_regions += 1
        namespace = f"BB6.Agent18{module}"
        imports = set()
        body = []
        counter = 0

        def emit_audit(p, cut, node, pexpr, local_name=None):
            nonlocal counter
            if local_name is None:
                counter += 1
                local_name = f"auditPart{counter}"
            if size(node) <= AUDIT_LIMIT:
                body.append(
                    f"def {local_name} : Audit := {render(p, cut, node, imports)}\n"
                    f"theorem {local_name}_checked : BB6.Agent29CanonicalFast.check 2100 {pexpr} {cut} {local_name} = true := "
                    f"by rw [← BB6.Agent29CanonicalPrefix.prefixCheck_eq]; rfl\n"
                )
                return local_name
            assert node[0] == "split"
            _, n, s, children = node
            assert len(children) == 24 and p[s] == "---" and s // 2 < cut
            terms, checks = [], []
            for j, (mv, child) in enumerate(zip(MOVES, children)):
                if j % 6 > cut:
                    assert child == ["skip"]
                    terms.append("(.last 0 (0,false))")
                    checks.append("(by rfl)")
                else:
                    child_expr = f"(refine {pexpr} {slot(s)} (some {move(mv)}))"
                    cn = emit_audit(refine(p, s, mv), max(cut, j % 6 + 1), child, child_expr)
                    terms.append(cn)
                    checks.append(cn + "_checked")
            xs = "[" + ",".join(terms) + "]"
            body.append(
                f"def {local_name} : Audit := .split {n} {slot(s)} (byMove {xs})\n"
                f"theorem {local_name}_checked : BB6.Agent29CanonicalFast.check 2100 {pexpr} {cut} {local_name} = true :=\n"
                f"  split24 2100 {pexpr} {cut} {n} {slot(s)} {xs} (by rfl)\n    "
                + "\n    ".join(checks) + "\n"
            )
            return local_name

        def audit_cover(p, cut, node, name):
            tab = f"{name}_table"
            audit = f"{name}_audit"
            body.append(f"def {tab} : PartialMachine := {literal(p)}\n")
            emit_audit(p, cut, node, tab, audit)
            body.append(
                f"theorem {name}_cover : Cover (WeightedBound 2100) {tab} :=\n"
                f"  Cover.leaf _ (BB6.Agent29CanonicalFast.bound 2100 {tab} {cut} {audit}\n"
                f"    (by decide) (supportOK_sound _ _ (by decide)) (by decide)\n"
                f"    (BB6.Agent18CanonicalJoin.fromCodes_nohalt _) {audit}_checked)\n"
            )
            return tab, f"{name}_cover"

        root = "regionRoot"
        if size(node) <= REGION_LIMIT:
            tab, proof = audit_cover(p, cut, node, root)
        else:
            assert node[0] == "split"
            _, n, s, children = node
            assert len(children) == 24 and p[s] == "---" and s // 2 < cut
            tab = root + "_table"
            proof = root + "_cover"
            body.append(f"def {tab} : PartialMachine := {literal(p)}\n")
            terms = []
            for j, (mv, child) in enumerate(zip(MOVES, children)):
                if j % 6 > cut:
                    assert child == ["skip"]
                    terms.append("(by omega)")
                    continue
                cp = refine(p, s, mv)
                cc = max(cut, j % 6 + 1)
                if size(child) > INLINE_LIMIT:
                    submodule = f"{module}S{j:02d}"
                    subtab, subproof = write_region(cp, cc, child, submodule)
                    imports.add(submodule)
                else:
                    subtab, subproof = audit_cover(cp, cc, child, f"local{j:02d}")
                terms.append(
                    f"(fun _ => BB6.Agent18CanonicalJoin.transport _ {subtab} (by decide) {subproof})"
                )
            body.append(
                f"theorem {proof} : Cover (WeightedBound 2100) {tab} :=\n"
                f"  BB6.Agent18CanonicalJoin.join24 2100 {tab} {cut} {n} {slot(s)}\n"
                f"    (by decide) (supportOK_sound _ _ (by decide)) (by decide) (by decide)\n    "
                + "\n    ".join(terms) + "\n"
            )

        body.append(f"#print axioms {proof}\n")
        if final is not None:
            final_name, final_expr = final
            body.append(
                f"theorem {final_name} : Cover (WeightedBound 2100) {final_expr} :=\n"
                f"  BB6.Agent18CanonicalJoin.transport _ {tab} (by decide) {proof}\n"
                f"#print axioms {final_name}\n"
            )

        import_lines = "".join(f"import {m}\n" for m in sorted(imports))
        (out / f"{module}.lean").write_text(
            f"import Raw36D104CoverBase\n{import_lines}" +
            header(namespace) + "\n".join(body) + f"\nend {namespace}\n"
        )
        return f"{namespace}.{tab}", f"{namespace}.{proof}"

    for i in BRANCHES:
        branch = read_kid(i)["tree"]
        module = f"Raw36D104Kid{i:02d}"
        child_expr = f"({base_ns}.d104Child {move(MOVES[i])})"
        child_table = refine(parse(PARENT), root_slot, MOVES[i])
        child_cut = max(CUT, i % 6 + 1)
        before = generated_regions
        write_region(child_table, child_cut, branch, module,
                     (f"kid{i:02d}_cover", child_expr))
        print(f"generated kid{i:02d}: nodes={size(branch)} regions={generated_regions-before}", flush=True)
        del branch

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
            scan(refine(parse(PARENT), root_slot, MOVES[i]), read_kid(i)["tree"], max(CUT, i % 6 + 1))
    if rendered != opens or used != opens:
        raise ValueError(f"tree traversal open-key mismatch: rendered={len(rendered)} used={len(used)} expected={len(opens)}")

    root_ns = "BB6.Agent18D104Cut"
    root_lines = [
        "import Raw36D104CoverBase",
        *[f"import Raw36D104Kid{i:02d}" for i in BRANCHES],
        "open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot",
        f"namespace {root_ns}",
        "theorem d104_full_cover : Cover (WeightedBound 2100) parent :=",
        "  cut2100",
    ]
    root_lines += [f"    BB6.Agent18Raw36D104Kid{i:02d}.kid{i:02d}_cover" for i in BRANCHES]
    root_lines += ["#print axioms d104_full_cover", f"end {root_ns}"]
    (out / "Raw36D104Cover.lean").write_text("\n".join(root_lines) + "\n")
    (out / "tree-summary.json").write_text(json.dumps({
        "parent": PARENT, "cut": CUT, "open": len(opens),
        "branches": BRANCHES, "rendered": len(rendered), "far": len(far),
        "proven": kinds["proven"], "cycle": kinds["cycle"], "last": kinds["last"],
        "weighted_bound": 2100, "semantic_regions": generated_regions,
        "open_sha256": digest,
        "region_limit": REGION_LIMIT, "inline_limit": INLINE_LIMIT,
    }, indent=2, sort_keys=True) + "\n")
    print("generated complete D104 parent Cover source", flush=True)

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--census", type=Path, required=True, help="directory of kid00.json ... kid23.json")
    ap.add_argument("--far", type=Path, required=True)
    ap.add_argument("--proofs", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    generate(args.census, args.far, args.proofs, args.out)
