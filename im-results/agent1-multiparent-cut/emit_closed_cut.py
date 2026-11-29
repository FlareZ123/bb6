"""Opt-in compositional emitter for fully closed multiparent Cut trees.

The original Cut, checker and proof interface are preserved. Large trees are
partitioned into bounded decidable chunks and assembled with ClosedCut.split.
No discovery result is trusted: each chunk is checked by Lean, and the final
root uses the same original-machine soundness theorem and axiom audit.
"""
from pathlib import Path


def size(tree):
    return 1 if isinstance(tree, str) else 1 + sum(map(size, tree[2]))


def valid_indices(cut):
    return [12*w + 6*r + q for q in range(min(cut, 5)+1)
            for w in range(2) for r in range(2)]


def move(i):
    return f"⟨{str(bool(i//12)).lower()},{str(bool((i%12)//6)).lower()},{i%6}⟩"


def move_cases(cut, names, indent="  "):
    qs = list(range(min(cut, 5)+1))
    return (indent + "rcases mv with ⟨w,r,q⟩\n"
            + indent + f"change q.val ≤ {cut} at hv\n"
            + indent + "have hq : " + " ∨ ".join(f"q = {q}" for q in qs) + " := by omega\n"
            + indent + "rcases hq with " + "|".join("rfl" for _ in qs) + "\n"
            + indent + "all_goals cases w <;> cases r\n"
            + "".join(indent + f"· exact {names[i]}\n" for i in valid_indices(cut)))


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"unexpected generated source: expected exactly one {old!r}")
    return source.replace(old, new, 1)


def rewrite(name, cfg, kids, targets, output, render, count):
    """Rewrite only a closed root, retaining names and theorem statements."""
    output = Path(output)
    cap = int(cfg["closed_cut_chunk_nodes"])
    group_cap = int(cfg.get("closed_cut_group_nodes", 3*cap))
    if not 1 <= cap <= group_cap:
        raise ValueError("invalid closed-cut chunk/group size")
    B = int(cfg.get("bound", 1000))
    prefix, cut, holes = name.title(), cfg["cut"], cfg["holes"]
    valid = valid_indices(cut)
    if any(count(kids[i]) != 0 for i in valid):
        raise ValueError("compositional closed-cut mode requires a zero residual frontier")
    for old in output.glob(f"{prefix}Kid??Part*.lean"):
        old.unlink()
    ns = f"BB6.Agent1{prefix}"
    head = ("set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
            f"namespace {ns}\n"
            "open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut\n")
    tail = f"end {ns}\n"
    base_imports = f"import {prefix}Base\nimport CutComposition\n"
    source_imports = {
        f"BB6Generated.{t['module']}.{t.get('source_table','sourceTable')}":
        t.get("import_module", "BB6Generated." + t["module"]) for t in targets
    }

    def leaf_imports(tree):
        if isinstance(tree, str):
            return {source_imports[tree.split()[1]]} if tree.startswith(".bounded ") else set()
        return set().union(*(leaf_imports(t) for t in tree[2]))

    totals = {"chunk_nodes": cap, "group_nodes": group_cap, "groups": 0,
              "chunks": 0, "joins": 0, "original_nodes": 1+sum(size(kids[i]) for i in valid)}
    for i in valid:
        kid = f"kid{i:02}"
        cert = f"certificate{i:02}"
        kidfile = output / f"{prefix}Kid{i:02}.lean"
        p = f"(child {move(i)})"
        child_cut = max(cut, i%6+1)
        child_holes = holes-1
        if size(kids[i]) <= cap:
            # Preserve the original small checker proof exactly.
            source = "import CutComposition\n" + kidfile.read_text()
            decl = (f"theorem {cert} : ClosedCut {B} {p} {child_cut} {child_holes} {kid} := by\n"
                    f"  exact ClosedCut.of_checks checked{i:02} count{i:02} mass{i:02}\n")
            kidfile.write_text(replace_once(source, tail, decl + tail))
            continue

        serial = 0
        group = []
        group_size = 0
        group_imports = set()
        modules = []
        joins = []

        def flush():
            nonlocal group, group_size, group_imports
            if not group:
                return
            mod = f"{prefix}Kid{i:02}Part{len(modules):04}"
            (output / (mod+".lean")).write_text(
                "".join(f"import {m}\n" for m in sorted(group_imports)) + base_imports
                + head + "\n".join(group) + tail)
            modules.append(mod)
            group, group_size, group_imports = [], 0, set()
            totals["groups"] += 1

        def emit(t, table, c, h):
            nonlocal serial, group_size
            serial += 1
            node = f"part{i:02}_{serial:05}"
            proof = f"{node}_certificate"
            n_nodes = size(t)
            signature = f"theorem {proof} : ClosedCut {B} {table} {c} {h} {node} := by\n"
            if n_nodes <= cap:
                if group and group_size+n_nodes > group_cap:
                    flush()
                group.append(f"def {node} : Cut := {render(t)}\n" + signature
                             + "  exact ClosedCut.of_checks (by decide) (by decide) (by decide)\n")
                group_size += n_nodes
                group_imports.update(leaf_imports(t))
                totals["chunks"] += 1
                return node, proof
            n, slot, children, actual_cut = t
            if c != actual_cut or h <= 0:
                raise ValueError("inconsistent cut/hole count in join")
            child_nodes, child_proofs = {}, {}
            for j in valid_indices(c):
                child_nodes[j], child_proofs[j] = emit(
                    children[j], f"(refine {table} {slot} (some {move(j)}))",
                    max(c, j%6+1), h-1)
            fn = f"{node}_kids"
            entries = ",".join(child_nodes.get(j, ".unresolved") for j in range(24))
            joins.append(f"def {fn} : Move → Cut := byCutMove [{entries}]\n"
                         f"def {node} : Cut := .split {n} {slot} {fn}\n"
                         + signature
                         + f"  change ClosedCut {B} {table} {c} {h} (.split {n} {slot} {fn})\n"
                         + "  apply ClosedCut.split\n  · decide\n  · intro mv hv\n"
                         + move_cases(c, child_proofs, "    "))
            totals["joins"] += 1
            return node, proof

        node, proof = emit(kids[i], p, child_cut, child_holes)
        flush()
        kidfile.write_text("".join(f"import {m}\n" for m in modules) + base_imports + head
                           + "\n".join(joins)
                           + f"def {kid} : Cut := {node}\n"
                           + f"theorem {cert} : ClosedCut {B} {p} {child_cut} {child_holes} {kid} := by\n"
                           + f"  exact {proof}\n"
                           + f"theorem checked{i:02} : check {B} {p} {child_cut} {kid} = true := by\n  exact {cert}.checked\n"
                           + f"theorem count{i:02} : (residuals {p} {child_cut} {kid}).length = 0 := by\n  exact congrArg List.length {cert}.empty\n"
                           + f"theorem mass{i:02} : openMass {child_holes} {child_cut} {kid} = 0 := by\n  exact {cert}.mass_zero\n"
                           + tail)

    rootfile = output / f"{prefix}.lean"
    root = rootfile.read_text()
    frontier = f"def frontier := residuals parent {cut} parentCut\n"
    certs = {i: f"certificate{i:02}" for i in valid}
    root_cert = (f"theorem kids_certificate (mv : Move) (hv : mv.next.val ≤ {cut}) :\n"
                 f"    ClosedCut {B} (child mv) (nextCut {cut} mv) {holes-1} (kids mv) := by\n"
                 + move_cases(cut, certs)
                 + f"theorem parent_certificate : ClosedCut {B} parent {cut} {holes} parentCut := by\n"
                 + "  exact ClosedCut.split parent_query kids_certificate\n")
    root = replace_once(root, frontier, root_cert + frontier)
    root = replace_once(root, "theorem frontier_count : frontier.length = 0 := by decide\n",
                        "theorem frontier_count : frontier.length = 0 := by\n  exact congrArg List.length parent_certificate.empty\n")
    root = replace_once(root, f"theorem frontier_mass : openMass {holes} {cut} parentCut = 0 := by decide\n",
                        f"theorem frontier_mass : openMass {holes} {cut} parentCut = 0 := by\n  exact parent_certificate.mass_zero\n")
    # Avoid destructing/reducing the whole closed residual list again.
    root = replace_once(root, "    have hcount := frontier_count\n"
                        "    have hnil : frontier = [] := by\n"
                        "      cases h : frontier with\n"
                        "      | nil => rfl\n"
                        "      | cons e es => simp [h] at hcount\n",
                        "    have hnil : frontier = [] := parent_certificate.empty\n")
    for i in valid:
        child_cut = max(cut, i%6+1)
        residual = f"residuals (child {move(i)}) {child_cut} kid{i:02}"
        root = replace_once(root, f"    have hcount := count{i:02}\n"
                            f"    have hnil : {residual} = [] := by\n"
                            f"      cases h : {residual} with\n"
                            "      | nil => rfl\n"
                            "      | cons e es => simp [h] at hcount\n",
                            f"    have hnil : {residual} = [] := certificate{i:02}.empty\n")
    rootfile.write_text(root)
    return totals
