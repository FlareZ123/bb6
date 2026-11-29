#!/usr/bin/env python3
"""Emit kernel-checkable Cut trees for the parameterized first-hole parent-cover driver."""
from __future__ import annotations
import json
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
CONFIG = json.loads((HERE / "parents.json").read_text())
B = 1000

def read(lines, expected=None, targets=()):
    table, *values = next(lines).split()
    cut, typ, n, slot, end, period, direction, blank = map(int, values)
    if expected is not None:
        assert (table, cut) == expected, ((table, cut), expected)
    if typ == 0:
        return ".unresolved"
    if typ == 2:
        return f".closed (.cycle {end} {period} {str(bool(direction)).lower()} ({blank}))"
    if typ == 3:
        return f".state {n}"
    if typ == 5:
        target = targets[n]
        assert table == target["table"].replace("_", "")
        return f".bounded BB6Generated.{target['module']}.{target.get('source_table','sourceTable')} {B} {target['safe']}"
    slot_term = f"({slot//2},{str(bool(slot%2)).lower()})"
    if typ == 1:
        return f".closed (.last {n} {slot_term})"
    assert typ == 4 and table[3*slot:3*slot+3] == "---"
    kids = [".unresolved"] * 24
    for q in range(min(cut, 5) + 1):
        for write in range(2):
            for right in range(2):
                index = 12*write + 6*right + q
                instruction = f"{write}{'R' if right else 'L'}{chr(65+q)}"
                child = table[:3*slot] + instruction + table[3*slot+3:]
                kids[index] = read(lines, (child, max(cut, q+1)), targets)
    return (n, slot_term, kids, cut)

def render(tree):
    if isinstance(tree, str):
        return tree
    n, slot, kids, _ = tree
    return ".split " + str(n) + " " + slot + " (byCutMove [\n" + ",\n".join(
        render(child) for child in kids
    ) + "\n])"

def count(tree):
    if isinstance(tree, str):
        return int(tree == ".unresolved")
    _, _, kids, cut = tree
    return sum(count(kids[12*w + 6*r + q])
               for q in range(min(cut,5)+1) for w in range(2) for r in range(2))

def mass(tree, holes, cut):
    if isinstance(tree, str):
        return 25**holes if tree == ".unresolved" else 0
    _, _, kids, split_cut = tree
    total = 0
    for q in range(min(split_cut,5)+1):
        for w in range(2):
            for r in range(2):
                factor = 6-split_cut if q == split_cut else 1
                child_cut = max(split_cut, q+1)
                total += factor * mass(kids[12*w+6*r+q], holes-1, child_cut)
    return total

def bounded_ids(tree, targets):
    # Index exact source identifiers once, then visit the tree once.
    # The old substring scan was O(nodes * targets) and could confuse prefixes.
    index = {}
    for i, target in enumerate(targets):
        ident = f"BB6Generated.{target['module']}.{target.get('source_table','sourceTable')}"
        index.setdefault(ident, []).append(i)
    used = set()
    stack = [tree]
    while stack:
        t = stack.pop()
        if isinstance(t, str):
            if t.startswith(".bounded "):
                used.update(index[t.split()[1]])
        else:
            stack.extend(t[2])
    return sorted(used)

def main():
    if len(sys.argv) != 4:
        raise SystemExit("usage: emit.py PARENT ROOT.tsv OUTPUT_DIR")
    name, tsv, output = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
    cfg = CONFIG[name]
    global B
    B = int(cfg.get("bound", 1000))
    output.mkdir(parents=True, exist_ok=True)
    lines = iter(tsv.read_text().splitlines())
    target_path = output.parent / "targets.json"
    targets = json.loads(target_path.read_text()) if target_path.exists() else cfg.get("certified", [])
    root = read(lines, (cfg["table"], cfg["cut"]), targets)
    assert next(lines, None) is None
    assert isinstance(root, tuple), "root must split at its first unassigned query"
    n, slot_term, kids, _ = root
    assert n == cfg["query_steps"], (n, cfg["query_steps"])
    assert slot_term == f"({cfg['query_slot']//2},{str(bool(cfg['query_slot']%2)).lower()})"
    assert cfg["holes"] == cfg["table"].count("---")
    valid = []
    branch_rows = []
    for q in range(min(cfg["cut"],5)+1):
        for w in range(2):
            for r in range(2):
                index = 12*w + 6*r + q
                valid.append(index)
                tree = kids[index]
                child_cut = max(cfg["cut"], q+1)
                residual_count = count(tree)
                open_mass = mass(tree, cfg["holes"]-1, child_cut)
                branch_rows.append({
                    "index": index, "write": w, "right": r, "next_state": q,
                    "residual_count": residual_count, "open_mass": open_mass,
                    "closed": residual_count == 0
                })
                mv = f"⟨{str(bool(w)).lower()},{str(bool(r)).lower()},{q}⟩"
                target_imports = "".join("import " + targets[i].get("import_module", "BB6Generated." + targets[i]["module"]) + "\n" for i in bounded_ids(tree, targets))
                source = target_imports + (
                    f"import {name.title()}Base\n"
                    "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
                    f"namespace BB6.Agent1{name.title()}\n"
                    "open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut\n"
                    f"def kid{index:02} : Cut := {render(tree)}\n"
                    f"theorem checked{index:02} : check {B} (child {mv}) {child_cut} kid{index:02} = true := by decide\n"
                    f"theorem count{index:02} : (residuals (child {mv}) {child_cut} kid{index:02}).length = {residual_count} := by decide\n"
                    f"theorem mass{index:02} : openMass {cfg['holes']-1} {child_cut} kid{index:02} = {open_mass} := by decide\n"
                    f"end BB6.Agent1{name.title()}\n"
                )
                (output / f"{name.title()}Kid{index:02}.lean").write_text(source)

    prefix = name.title()
    namespace = f"BB6.Agent1{prefix}"
    imports = "".join(f"import {prefix}Kid{i:02}\n" for i in valid)
    source = imports + f"import {prefix}Base\nimport Raw131Adapter\n"
    source += (
        "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
        f"namespace {namespace}\n"
        "open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut\n"
        "def kids : Move → Cut := byCutMove ["
        + ",".join(f"kid{i:02}" if i in valid else ".unresolved" for i in range(24))
        + "]\n"
    )
    q_values = list(range(min(cfg["cut"],5)+1))
    source += (
        f"theorem kids_checked (mv : Move) (hv : mv.next.val ≤ {cfg['cut']}) :\n"
        f"    check {B} (child mv) (nextCut {cfg['cut']} mv) (kids mv) = true := by\n"
        "  rcases mv with ⟨w,r,q⟩\n"
        f"  change q.val ≤ {cfg['cut']} at hv\n"
        "  have hq : " + " ∨ ".join(f"q = {q}" for q in q_values) + " := by omega\n"
        "  rcases hq with " + "|".join("rfl" for _ in q_values) + "\n"
        "  all_goals cases w <;> cases r\n"
    )
    for q in q_values:
        for index in (q, q+6, q+12, q+18):
            source += f"  · exact checked{index:02}\n"
    state, symbol = cfg["query_slot"]//2, str(bool(cfg["query_slot"]%2)).lower()
    source += (
        f"def parentCut : Cut := .split {n} ({state},{symbol}) kids\n"
        f"theorem parent_checked : check {B} parent {cfg['cut']} parentCut = true := by\n"
        f"  change (BB6.Agent10ZipAudit.zipQueryOK {B} parent {n} ({state},{symbol}) &&\n"
        f"    BB6.Agent31ThreeHole.allMoves (fun mv =>\n"
        f"      if mv.next.val ≤ {cfg['cut']} then check {B} (child mv) (nextCut {cfg['cut']} mv) (kids mv) else true)) = true\n"
        "  simp only [Bool.and_eq_true]\n"
        "  refine ⟨parent_query, BB6.Agent31ThreeHole.allMoves_of _ ?_⟩\n"
        "  intro mv\n"
        f"  by_cases h : mv.next.val ≤ {cfg['cut']}\n"
        "  · simp [h, kids_checked mv h]\n"
        "  · simp [h]\n"
        "def frontier := residuals parent " + str(cfg["cut"]) + " parentCut\n"
    )
    if cfg.get("compositional_partial_summary") and count(root) > 0:
        count_names = ", ".join(f"count{i:02}" for i in valid)
        mass_names = ", ".join(f"mass{i:02}" for i in valid)
        source += (
            "theorem residuals_split_summary (p : PartialMachine) (cut n : Nat) (s : Slot) (kids : Move → Cut) :\n"
            "    residuals p cut (.split n s kids) =\n"
            "      (moves.filter (fun mv => decide (mv.next.val ≤ cut))).flatMap (fun mv =>\n"
            "        (residuals (refine p s (some mv)) (nextCut cut mv) (kids mv)).map\n"
            "          (fun e => (mv :: e.1,e.2))) := by rfl\n"
            "theorem openMass_split_summary (holes cut n : Nat) (s : Slot) (kids : Move → Cut) :\n"
            "    openMass holes cut (.split n s kids) =\n"
            "      (moves.filter (fun mv => decide (mv.next.val ≤ cut))).foldl\n"
            "        (fun acc mv => acc + (if mv.next.val = cut then 6-cut else 1) *\n"
            "          openMass (holes-1) (nextCut cut mv) (kids mv)) 0 := by rfl\n"
            f"theorem frontier_count : frontier.length = {count(root)} := by\n"
            "  unfold frontier parentCut\n"
            "  rw [residuals_split_summary]\n"
            "  simp only [List.length_flatMap, List.length_map]\n"
            f"  simp [moves, kids, byCutMove, {count_names}]\n"
            "  norm_num\n"
            f"theorem frontier_mass : openMass {cfg['holes']} {cfg['cut']} parentCut = {mass(root,cfg['holes'],cfg['cut'])} := by\n"
            "  unfold parentCut\n"
            "  rw [openMass_split_summary]\n"
            f"  simp [moves, kids, byCutMove, nextCut, {mass_names}]\n"
            "  norm_num\n"
        )
    else:
        source += (
            f"theorem frontier_count : frontier.length = {count(root)} := by decide\n"
            f"theorem frontier_mass : openMass {cfg['holes']} {cfg['cut']} parentCut = {mass(root,cfg['holes'],cfg['cut'])} := by decide\n"
        )
    source += (
        f"theorem parent_refinement (T : Nat) (hT : {B} ≤ T)\n"
        "    (hrest : ∀ e ∈ frontier, ∀ m, compatible e.2 m → WeightedBound T m)\n"
        "    (m : Machine) (hm : compatible parent m) : WeightedBound T m := by\n"
        f"  exact BB6.Agent46CanonicalCut.bound_of_residuals {B} T parent {cfg['cut']} parentCut hT (by omega)\n"
        "    parent_support parent_root parent_nohalt parent_checked hrest m\n"
        "    (compatible_quotient_of_compatible parent m hm)\n"
    )
    if count(root) == 0:
        source += (
            f"theorem parent_cover : Cover (WeightedBound {B}) parent := by\n"
            "  apply Cover.leaf\n  intro m hm\n"
            f"  have hrest : ∀ e ∈ frontier, ∀ m, compatible e.2 m → WeightedBound {B} m := by\n"
            "    intro e he m hm'\n"
            "    have hcount := frontier_count\n"
            "    have hnil : frontier = [] := by\n"
            "      cases h : frontier with\n"
            "      | nil => rfl\n"
            "      | cons e es => simp [h] at hcount\n"
            "    simp [hnil] at he\n"
            f"  exact parent_refinement {B} (by omega) hrest m hm\n"
        )
    closed = [row["index"] for row in branch_rows if row["closed"]]
    for index in closed:
        w, r, q = index//12, (index%12)//6, index%6
        mv = f"⟨{str(bool(w)).lower()},{str(bool(r)).lower()},{q}⟩"
        child_cut = max(cfg["cut"],q+1)
        source += (
            f"theorem child_cover{index:02} : Cover (WeightedBound {B}) (child {mv}) := by\n"
            "  apply Cover.leaf\n  intro m hm\n"
            f"  have hrest : ∀ e ∈ residuals (child {mv}) {child_cut} kid{index:02},\n"
            f"      ∀ m, compatible e.2 m → WeightedBound {B} m := by\n"
            "    intro e he m hm'\n"
            f"    have hcount := count{index:02}\n"
            f"    have hnil : residuals (child {mv}) {child_cut} kid{index:02} = [] := by\n"
            f"      cases h : residuals (child {mv}) {child_cut} kid{index:02} with\n"
            "      | nil => rfl\n"
            "      | cons e es => simp [h] at hcount\n"
            "    simp [hnil] at he\n"
            f"  exact BB6.Agent46CanonicalCut.bound_of_residuals {B} {B} (child {mv}) {child_cut} kid{index:02}\n"
            f"    (by omega) (by omega) (child_support {mv}) (child_root {mv})\n"
            f"    (child_nohalt {mv}) checked{index:02} hrest m\n"
            f"    (compatible_quotient_of_compatible (child {mv}) m hm)\n"
        )
    source += (
        "#print axioms parent_refinement\n"
        "#print axioms frontier_count\n#print axioms frontier_mass\n"
        + ("#print axioms parent_cover\n" if count(root) == 0 else "")
        + "".join(f"#print axioms child_cover{i:02}\n" for i in closed)
        + "end " + namespace + "\n"
    )
    (output / f"{prefix}.lean").write_text(source)
    summary = {
        "parent": name, "table": cfg["table"], "cut": cfg["cut"],
        "holes": cfg["holes"], "first_query_steps": n,
        "first_query_slot": cfg["query_slot"],
        "frontier_count": count(root),
        "frontier_mass": mass(root,cfg["holes"],cfg["cut"]),
        "certified_bounded_leaves": [targets[i]["module"] for i in bounded_ids(root, targets)],
        "branches": branch_rows, "closed_first_level_children": closed,
        "parent_cover_emitted": count(root) == 0
    }
    if cfg.get("closed_cut_chunk_nodes"):
        from emit_closed_cut import rewrite
        summary["compositional_closed_cut"] = rewrite(name, cfg, kids, targets, output, render, count)
    (output / "summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary,indent=2))

if __name__ == "__main__":
    main()
