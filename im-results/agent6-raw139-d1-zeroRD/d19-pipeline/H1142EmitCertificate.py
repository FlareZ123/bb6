#!/usr/bin/env python3
"""Translate a regular H1142 invariant into a self-contained Lean certificate.

Input: {"edges": [{"0": 0, ...}, ...], "finals": [state,...]}
(start = 0, missing transitions reject), or the two-sided certificate format
used by H1142Regular.py. The generated proof is accepted only by Lean's kernel.
"""
from collections import defaultdict
import argparse
import json
from pathlib import Path
from H1142Regular import C0, F1, determinize, invariant_nfa, relation


def load_dfa(data):
    if 'l0' in data:
        g, f = invariant_nfa(data)
        return determinize([0], lambda s: ((a, t) for a, ts in g[s].items() for t in ts), lambda s: s == f)
    if isinstance(data, list):
        edges, finals = data
    else:
        edges, finals = data['edges'], data['finals']
    return [{int(a): int(t) for a, t in d.items()} for d in edges], set(finals)


def certificate(data):
    g, f = load_dfa(data)
    assert g and f <= set(range(len(g)))
    assert all(0 <= a < 14 and 0 <= t < len(g) for d in g for a, t in d.items())
    sink = len(g)
    table = [[d.get(a, sink) for a in range(14)] for d in g] + [[sink] * 14]
    def step(s, a): return table[s][a] if a < 14 else sink
    assert step(0, 0) == 0, 'left padding condition'
    assert all((s in f) == (step(s, 0) in f) for s in range(sink + 1)), 'right padding condition'
    def guard(s, a):
        k, q = s
        return step(k, a), q if a <= 1 else 1 if q == 0 and a == C0 else 2
    def accept(s): return s[0] in f and s[1] == 1
    seed = (0, 0)
    for a in (1, 1, C0): seed = guard(seed, a)
    assert accept(seed), 'seed condition'
    R, F = relation()
    assert len(F) == 1
    initial = (0, (0, 0), (0, 0))
    graph = [initial]; ids = {initial: 0}; parent = [None]
    for i, (t, l, r) in enumerate(graph):
        if t in F and accept(l) and not accept(r):
            x = []; y = []; k = i
            while parent[k] is not None:
                k, a, b = parent[k]; x.append(a); y.append(b)
            raise ValueError(f'not inductive: {x[::-1]} -> {y[::-1]}')
        for (a, b), u in R[t].items():
            v = (u, guard(l, a), guard(r, b))
            if v not in ids:
                ids[v] = len(graph); graph.append(v); parent.append((i, a, b))
    return table, f, graph


def emit(table, f, graph):
    n = len(table)
    rows = ',\n  '.join('[' + ','.join(map(str, row)) + ']' for row in table)
    finals = ','.join(map(str, sorted(f)))
    triples = ',\n  '.join(f'({t},({l},{lp}),({r},{rp}))' for t, (l, lp), (r, rp) in graph)
    return f'''import H1142RegularCertificate

namespace BB6.Agent6H1142.Regular.Emitted
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent6H1142 BB6.Agent6H1142.Regular
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def tab : List (List (Fin {n})) := [
  {rows}]
def finals : List (Fin {n}) := [{finals}]
def D : WordDFA (Fin {n}) :=
  ⟨0,fun s a => ((tab[s.val]?.getD [])[a]?.getD {n-1}),fun s => finals.contains s⟩
def graph : List (Nat × (Fin {n} × Nat) × (Fin {n} × Nat)) := [
  {triples}]

theorem zero_start : D.step D.start 0 = D.start := by decide
theorem zero_final : ∀ s, D.final (D.step s 0) = D.final s := by decide
theorem seed_ok : (guarded D).accept (word seed) := by decide
theorem graph_ok : graphCheck (guarded D) graph = true := by decide
theorem nonhalt (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_dfa_certificate D graph zero_start zero_final seed_ok graph_ok m hm
#print axioms nonhalt
end BB6.Agent6H1142.Regular.Emitted
'''


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('invariant', type=Path)
    p.add_argument('output', type=Path)
    args = p.parse_args()
    table, f, graph = certificate(json.loads(args.invariant.read_text()))
    args.output.write_text(emit(table, f, graph))
    print(f'{len(table)} DFA states (including sink), {len(graph)} product states; wrote {args.output}')
