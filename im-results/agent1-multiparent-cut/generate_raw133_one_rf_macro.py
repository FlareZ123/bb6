#!/usr/bin/env python3
"""Discover and emit the exact Raw133 D1=1RF C-to-C macro invariant.

The discovery is not trusted: every populated (pc,left,right) triple,
inverse edge, bitmask, push and blank condition is independently checked
in Lean.  Control 9 is rejecting.  Chunk proofs use kernel decide.
"""
from collections import defaultdict
from pathlib import Path
import sys

PROGRAM = [
    ("pop", 1, 1, 1), ("pop", 1, 2, 6), ("push", 1, 1, 3),
    ("push", 1, 1, 4), ("pop", 0, 5, 20), ("push", 0, 1, 0),
    ("pop", 1, 7, 10), ("pop", 1, 8, 13), ("pop", 1, 15, -1),
    None, ("push", 1, 1, 11), ("push", 1, 0, 12),
    ("push", 0, 1, 0), ("push", 1, 0, 14), ("push", 0, 0, 18),
    ("push", 0, 0, 16), ("push", 0, 1, 17), ("push", 0, 0, 18),
    ("push", 0, 1, 19), ("push", 0, 1, 0), ("push", 1, 0, 4),
]


def rle(n, cap):
    def push(x, b):
        bit, runs = x
        if bit != b:
            return b, (1,) + runs[:n-1]
        j = runs[0]
        if j == 0:
            return x
        return b, (min(j+1, cap),) + runs[1:]
    return (0, (0,)), push


def discover():
    desc = [rle(5, 13), rle(3, 13)]
    tab = [[d[0]] for d in desc]
    ids = [{d[0]: 0} for d in desc]
    cache = [{}, {}]
    edges = [defaultdict(set), defaultdict(set)]
    wait = [defaultdict(list), defaultdict(list)]
    seen, todo = set(), []
    for e in edges:
        e[0].add((0, 0))

    def add(x):
        if x[0] < 0:
            raise ValueError("reachable rejecting macro control")
        if x not in seen:
            seen.add(x)
            todo.append(x)
            if len(todo) > 100000:
                raise ValueError("certificate discovery limit exceeded")

    def pop(s, d, edge):
        pc, l, r = s
        bit, pre = edge
        dest = PROGRAM[pc][2+bit]
        add((dest, pre, r) if d == 0 else (dest, l, pre))

    def push(d, i, b):
        key = i, b
        if key in cache[d]:
            j = cache[d][key]
        else:
            y = desc[d][1](tab[d][i], b)
            j = ids[d].get(y)
            if j is None:
                j = len(tab[d])
                tab[d].append(y)
                ids[d][y] = j
            cache[d][key] = j
        edge = b, i
        if edge not in edges[d][j]:
            edges[d][j].add(edge)
            for s in wait[d][j]:
                pop(s, d, edge)
        return j

    left = push(0, push(0, 0, 1), 1)
    add((0, left, 0))
    for s in todo:
        pc, l, r = s
        op, d, b, nxt = PROGRAM[pc]
        idx = (l, r)[d]
        if op == "push":
            j = push(d, idx, b)
            add((nxt, j, r) if d == 0 else (nxt, l, j))
        else:
            wait[d][idx].append(s)
            for e in edges[d][idx]:
                pop(s, d, e)

    assert (len(tab[0]), len(tab[1]), len(seen)) == (137, 220, 9558)
    # Quotient each stack by equality of its complete safety context.
    # A context is (control, opposite-stack index).  The quotient safety
    # relation is rectangular on each pair of equivalence classes.
    maps = []
    for d in (0, 1):
        signatures = [set() for _ in tab[d]]
        for pc, l, r in seen:
            i, other = (l, r) if d == 0 else (r, l)
            signatures[i].add((pc, other))
        classes, mapping = {}, []
        for signature in signatures:
            mapping.append(classes.setdefault(frozenset(signature), len(classes)))
        maps.append(mapping)
    sizes = [len(set(mapping)) for mapping in maps]
    qe = [defaultdict(set), defaultdict(set)]
    qp = [{}, {}]
    for d, mapping in enumerate(maps):
        # Keep all inverse edges; choose one existing push per merged key.
        # Class 0 contains the original blank state and retains its loop.
        for k, es in edges[d].items():
            qe[d][mapping[k]].update((b, mapping[i]) for b, i in es)
        for (i, b), j in cache[d].items():
            qp[d].setdefault((mapping[i], b), mapping[j])
    qs = {(pc, maps[0][l], maps[1][r]) for pc, l, r in seen}

    # Independently validate the proposed compressed graph, including the
    # exact designated initial pushes. Lean repeats the checks from the
    # emitted certificate; the quotient construction is not trusted.
    for d in (0, 1):
        assert (0, 0) in qe[d][0]
    j = qp[0][0, 1]
    k = qp[0][j, 1]
    assert (1, 0) in qe[0][j] and (1, j) in qe[0][k]
    assert (0, k, 0) in qs
    for pc, l, r in qs:
        assert PROGRAM[pc] is not None
        op, d, b, nxt = PROGRAM[pc]
        idx = (l, r)[d]
        if op == "push":
            j = qp[d][idx, b]
            assert (b, idx) in qe[d][j]
            assert ((nxt, j, r) if d == 0 else (nxt, l, j)) in qs
        else:
            for bit, pre in qe[d][idx]:
                dest = PROGRAM[pc][2 + bit]
                assert ((dest, pre, r) if d == 0 else (dest, l, pre)) in qs

    return (
        [[sorted(qe[d][k]) for k in range(sizes[d])] for d in (0, 1)],
        [[[qp[d].get((k, b), 0) for b in (0, 1)]
          for k in range(sizes[d])] for d in (0, 1)],
        sorted(qs),
    )


def emit(out):
    edges, pushes, seen = discover()
    out.mkdir(parents=True, exist_ok=True)
    nl, nr = map(len, edges)
    chunks = (nl+15)//16
    print(f"macro invariant: left={nl}, right={nr}, triples={len(seen)}, chunks={chunks}")
    assert (nl, nr, len(seen), chunks) == (50, 79, 1216, 4)

    def stack(d):
        es = ",".join("[" + ",".join(
            f"({str(bool(b)).lower()},{i})" for b, i in row) + "]"
            for row in edges[d])
        ps = ",".join(f"({x},{y})" for x, y in pushes[d])
        return f"⟨#[{es}],#[{ps}]⟩"

    by_pc = [defaultdict(list) for _ in PROGRAM]
    for pc, l, r in seen:
        by_pc[pc][l].append(r)
    rows = [
        "#[" + ",".join(
            "([" + ",".join(map(str, by_pc[pc][l])) + "]," +
            str(sum(1 << r for r in by_pc[pc][l])) + ")"
            for l in range(nl)) + "]"
        for pc in range(len(PROGRAM))
    ]
    header = (
        "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
        "namespace BB6.Agent1Raw133OneRfData\nopen BB6.Agent1MacroStack\n"
    )
    end = "end BB6.Agent1Raw133OneRfData\n"
    name = "Raw133OneRfMacroData"
    (out / (name + ".lean")).write_text(
        "import Raw133MacroStack\n" + header +
        "def certificate : Cert := ⟨" + stack(0) + ",\n" + stack(1) +
        ",\n#[" + ",\n".join(rows) + "]⟩\n" + end
    )
    modules = []
    for pc in range(len(PROGRAM)):
        mod = f"Raw133OneRfMacroCheck{pc:02d}"
        modules.append(mod)
        names = [f"chk{pc}_{i}" for i in range(chunks)]
        text = "import " + name + "\n" + header
        text += "".join(
            f"theorem {nm} : checkChunk certificate {pc} {i} = true := by decide\n"
            for i, nm in enumerate(names)
        )
        text += (
            f"theorem row{pc} : checkRow certificate {pc} = true := by\n"
            "  unfold checkRow\n"
            f"  change (List.range {chunks}).all (checkChunk certificate {pc}) = true\n"
            "  simp only [List.range_succ,List.range_zero,List.all_append,List.all_cons,"
            "List.all_nil," + ",".join(names) + ",Bool.and_true]\n"
            f"#print axioms row{pc}\n"
        )
        (out / (mod + ".lean")).write_text(text + end)
    (out / "Raw133OneRfMacroChecked.lean").write_text(
        "".join("import " + mod + "\n" for mod in modules) + header +
        "theorem init : initOK certificate = true := by decide\n"
        "theorem checked : check certificate = true := by\n"
        "  unfold check\n"
        "  simp only [init,List.range_succ,List.range_zero,List.all_append,"
        "List.all_cons,List.all_nil," +
        ",".join(f"row{i}" for i in range(len(PROGRAM))) + ",Bool.and_true]\n"
        "#print axioms checked\n" + end
    )


if __name__ == "__main__":
    emit(Path(sys.argv[1]))
