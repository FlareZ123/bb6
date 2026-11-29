"""Emit exact source-checkable Covers for the two remaining D0=6 late split leaves.

Inputs: strong_emit JSONL, in action-code order 0..23, for both parents.
All input witnesses are untrusted; the imported original-source Lean checkers
validate the actual tables, complete TNF action partition and weighted cost.
"""
import json
import sys
from pathlib import Path
from emit_lean import HEADER, emit, ls, ar, boolean

BOUND = 20000
PARENTS = [(17,155,367,[7,24,11,20,14,17,6,13,12,11,8,24]),
           (19,578,566,[7,24,11,8,14,19,6,13,4,21,3,24])]

def generate(root: Path, out: Path, codes=(17, 19)):
    out.mkdir(parents=True, exist_ok=True)
    for code, ident, step, table in PARENTS:
        if code not in codes:
            continue
        data = [json.loads(line) for line in (root / f'd6c{code}' / f'late-{ident}.jsonl').read_text().splitlines()]
        assert len(data) == 24
        namespace = f'D6Late{code}'
        parts = [HEADER, 'import D1PackedTree\n', 'open BB6.Agent6D1TreeTools\n', f'namespace {namespace}\n']
        leaves = []
        for action, cert in enumerate(data):
            assert cert['id'] == action+1 and cert['p'] == table[:11]+[action]
            if cert['type'] in ('ng','block'):
                parts.append(emit(cert))
                leaves.append(f'.closed (.proven H{action+1}.ctr H{action+1}.never)')
            elif cert['type'] == 'hole':
                n,s,*_ = cert['witness']
                assert cert['p'].count(24) == 1 and cert['p'][s] == 24
                leaves.append(f'.closed (.last {n} ({s//2},{boolean(s%2)}))')
            elif cert['type'] == 'cycle':
                n,k,d,b,*_ = cert['witness']
                leaves.append(f'.closed (.cycle {n} {k} {boolean(d)} ({b}))')
            else:
                raise ValueError(cert['type'])
        # Import statements must precede commands in HEADER.
        parts[0] = 'import D1PackedTree\n' + parts[0]
        parts[1] = ''
        parts.extend([f'def p : PartialMachine := FAR.fromCodes {ls(table)}\n',
                      f'def tree : Tree {BOUND} := .split {step} (5,true) (kids {ar(leaves)})\n',
                      f'theorem cover : Cover (WeightedBound {BOUND}) p :=\n  BB6.Agent6D1PackedTree.cover {BOUND} {ls(table)} 6 tree (by decide) (by decide) (by decide) (by decide +kernel)\n',
                      '#print axioms cover\n',f'end {namespace}\n'])
        (out/f'{namespace}.lean').write_text(''.join(parts))

if __name__ == '__main__':
    codes = tuple(map(int, sys.argv[3:])) or (17, 19)
    assert set(codes) <= {17, 19}
    generate(Path(sys.argv[1]), Path(sys.argv[2]), codes)
