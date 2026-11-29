#!/usr/bin/env python3
"""Compress an existing expanded Raw34 depth-eight proof plan, without simulating any machines.
The output certificates are independently checked against the original root's residual roster.
"""
import argparse
import collections
import hashlib
import json
import re
from pathlib import Path


def split_top(s):
    stack, start, result = [], 0, []
    pairs = {'(': ')', '[': ']', '⟨': '⟩'}
    for i, c in enumerate(s):
        if c in pairs:
            stack.append(pairs[c])
        elif c in pairs.values():
            assert stack.pop() == c, s[:100]
        elif c == ',' and not stack:
            result.append(s[start:i].strip())
            start = i + 1
    assert not stack
    if s[start:].strip():
        result.append(s[start:].strip())
    return result


def slot_index(s):
    m = re.fullmatch(r'\(⟨(\d+), by decide⟩, (true|false)\)', s)
    assert m, s
    return 2 * int(m[1]) + (m[2] == 'true')


def sparse_rows(hard):
    rows = [tuple(map(int, ln.split())) for ln in hard.read_text().splitlines() if ln.strip()]
    assert len(rows) == 3233 and all(row[0] == i and len(row) == 13 for i, row in enumerate(rows))
    sparse = [(row[0], tuple(0 if c == 1 else c for c in row[1:]))
              for row in rows if (row[0] < 1960 and row[1:].count(1) == 2) or row[0] >= 1960]
    assert collections.Counter(row.count(0) for _, row in sparse) == {1: 1273, 2: 40}
    assert len(set(row for _, row in sparse)) == 1313
    return sparse


def generate(expanded, hard, output, shard_size):
    output.mkdir(parents=True, exist_ok=True)
    sparse = sparse_rows(hard)
    indices = {row: j for j, (_, row) in enumerate(sparse)}
    fmt = lambda row: '[' + ','.join(map(str, row)) + ']'
    ns = 'BB6.Agent40Raw34SparseEndgame'
    (output / 'Raw34SparseEndgameData.lean').write_text(
        'import Raw34SparseEndgameCore\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
        f'namespace {ns}\ndef sparseRows : List (List Nat) := [\n' +
        ',\n'.join('  ' + fmt(row) for _, row in sparse) + '\n]\nend ' + ns + '\n')
    stats, used, entries, base_rows = collections.Counter(), collections.Counter(), [], []
    choices = [1] + [a + q for q in range(6) for a in (2, 8, 14, 20)]
    for file in sorted(expanded.glob('Raw34PairFinal3233Shard*.lean')):
        text = file.read_text().split('def witnesses : List RowWitness := [\n', 1)[1].split('\n]', 1)[0]
        for line in text.splitlines():
            line = line.strip().rstrip(',')
            assert line.startswith('⟨') and line.endswith('⟩')
            i, row, slot, children = split_top(line[1:-1])
            row = tuple(json.loads(row))
            assert int(i) == len(entries) and len(row) == 12
            base_rows.append(row)
            if row in indices:
                j = indices[row]
                stats['sparse_root'] += 1
                used[j] += 1
                witness = f'.sparse {j}'
            else:
                k = slot_index(slot)
                assert row[k] == 0 and children.startswith('[') and children.endswith(']')
                children = split_top(children[1:-1])
                assert len(children) == 25
                compact = []
                for c, child in zip(choices, children):
                    p = row[:k] + (c,) + row[k+1:]
                    if p in indices:
                        j = indices[p]
                        used[j] += 1
                        stats['sparse_child'] += 1
                        compact.append(f'.sparse {j}')
                    elif child.startswith('.cert '):
                        stats['basic'] += 1
                        compact.append('.basic ' + child[6:])
                    else:
                        m = re.fullmatch(r'\.split (\(⟨\d+, by decide⟩, (?:true|false)\)) \[(.*)\]', child)
                        assert m, child[:200]
                        s = slot_index(m[1])
                        assert p[s] == 0 and all(v >= 2 for a, v in enumerate(p) if a != s), p
                        leaves = split_top(m[2])
                        assert len(leaves) == 25 and leaves[0].startswith('.cert '), (i, p, leaves[0])
                        stats['last'] += 1
                        compact.append('.last ' + m[1] + ' ' + leaves[0][6:])
                witness = '.branch ' + slot + ' [' + ', '.join(compact) + ']'
            entries.append('  ⟨' + fmt(row) + ', ' + witness + '⟩')
    assert len(entries) == 4274 and len(used) == 1313 and all(v == 1 for v in used.values()), (len(entries), len(used), stats)
    assert base_rows == [tuple(r) for r in json.loads((expanded/'residualRows.json').read_text())]
    names = []
    for start in range(0, len(entries), shard_size):
        name = f'Raw34SparseEndgameShard{start//shard_size:03d}'
        names.append(name)
        (output / (name + '.lean')).write_text(
            'import Raw34SparseEndgameData\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
            f'namespace {ns}.{name}\nopen BB6Coverage BB6.Agent50Raw34Plan {ns}\n'
            'def entries : List Entry := [\n' + ',\n'.join(entries[start:start+shard_size]) + '\n]\n'
            'def rows : List (List Nat) := entries.map Entry.codes\n'
            'theorem checked : entries.all (entryCheck sparseRows) = true := by decide +kernel\n'
            'theorem cover_mem (row : List Nat) (hr : row ∈ rows) : Cover (Good sparseRows) (table row) :=\n'
            '  bank_sound sparseRows entries checked row hr\n'
            '#print axioms cover_mem\n' + f'end {ns}.{name}\n')
    print(json.dumps({'rows': len(entries), 'sparse_rows': len(sparse), 'shards': len(names),
                      'counts': dict(stats), 'expanded_ordinary_checks_eliminated': 24*stats['last']}, indent=2))
    (output / 'manifest.json').write_text(json.dumps({'names':names, 'counts':dict(stats), 'row_count':len(entries), 'sparse_count':len(sparse)}, indent=2)+'\n')


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--expanded', type=Path, required=True)
    p.add_argument('--hard', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--shard-size', type=int, default=25)
    a = p.parse_args()
    generate(a.expanded, a.hard, a.output, a.shard_size)
