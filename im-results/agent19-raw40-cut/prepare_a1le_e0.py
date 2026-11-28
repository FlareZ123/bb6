#!/usr/bin/env python3
"""Rebuild the certified Raw40 A1=1LE E0=0RE child from its frozen recipe."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / 'agent32-raw59'))
from emit_rungram import emit
from compact_ngram import compact, compact_run, compact_lag

def expand(s):
    for part in s.split(','):
        bounds = list(map(int, part.split('-')))
        yield from range(bounds[0], bounds[-1] + 1)

def main():
    spec = json.loads((ROOT / 'a1le-e0-0RE-recipe.json').read_text())
    out = ROOT / 'a1le-e0' / '0RE'
    out.mkdir(parents=True, exist_ok=True)
    exe = out / 'enumerate_canon'
    subprocess.run(['g++', '-std=c++20', '-O3', str(ROOT / 'enumerate_canon.cpp'),
                    '-o', str(exe)], check=True)
    run = subprocess.run([str(exe), spec['parent']], cwd=out, check=True,
                         text=True, capture_output=True)
    (out / 'enum.log').write_text(run.stdout)
    assert int(re.search(r'maxscore=(\d+)', run.stdout)[1]) == spec['bound']
    for name, key in [('open.txt', 'open_sha256'), ('tree.json', 'tree_sha256')]:
        assert hashlib.sha256((out / name).read_bytes()).hexdigest() == spec[key]
    opens = (out / 'open.txt').read_text().splitlines()
    assert len(opens) == len(set(opens)) == spec['opens']
    ids, far, proven, cycles, mods = set(), {}, {}, [], []
    def claim(i, table=None):
        assert 0 <= i < len(opens) and i not in ids, i
        assert table is None or table == opens[i], i
        ids.add(i)
        return opens[i]
    for line in spec['farGroups'].splitlines():
        code, ranges = line.split()
        for i in expand(ranges):
            claim(i)
            far[i] = code
    ns = 'BB6.Agent19Raw40.E0Compact'
    for (kind, left, right), ranges in spec['compactGroups']:
        for i in expand(ranges):
            table = claim(i)
            if kind == 'n':
                record = compact(table, [left[0], right[0]])
            elif kind == 'r':
                record = compact_run(table, left, right)
            elif kind == 'l':
                record = compact_lag(table, left, right)
            else:
                raise ValueError(kind)
            mod = 'Raw40E0M' + str(i)
            body = emit(i, table, *record['dfa'], [record['states'], record['edges']])
            (ROOT / (mod + '.lean')).write_text(
                'import FastBiDFA\nset_option maxRecDepth 100000\n'
                'set_option maxHeartbeats 0\nnamespace ' + ns + '\n'
                'open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent1NGram BB6.Agent32FastBiDFA\n'
                + body + '\nend ' + ns + '\n')
            mods.append((i, mod))
            proven[table] = ns + '.M' + str(i)
    (ROOT / 'Raw40E0Compact.lean').write_text(
        ''.join('import ' + mod + '\n' for _, mod in sorted(mods)))
    for v in spec['proofs']:
        proven[claim(v['id'], v['table'])] = v['namespace']
    for v in spec['cycles']:
        table = claim(v['id'], v['table'])
        direction = 'R' if v['right'] else 'L'
        cycles.append(f"{table} {v['entry']} {v['period']} {direction} {v['boundary']}\n")
    assert ids == set(range(len(opens)))
    (out / 'far5.txt').write_text(''.join(f'{i} {code}\n' for i, code in sorted(far.items())))
    (out / 'proven.txt').write_text(''.join(f'{t} {ns}\n' for t, ns in proven.items()))
    (out / 'cycles.txt').write_text(''.join(cycles))
    env = dict(os.environ, RAW40_PROOF_IMPORTS='Raw40E0ModFive Raw40E0Triple Raw40E0Compact')
    subprocess.run([sys.executable, str(ROOT / 'certify_modular.py'), str(out),
                    str(out / 'shards'), spec['parent'], str(spec['bound']),
                    'Raw40A1LEE00RE', '96', '400'], env=env, check=True)
    manifest = json.loads((out / 'shards' / 'manifest.json').read_text())
    for module, _deps in manifest:
        shutil.copy2(out / 'shards' / (module + '.lean'), ROOT / (module + '.lean'))
    print('open', len(opens), 'FAR', len(far), 'compact', len(mods),
          'analytic', len(spec['proofs']), 'cycles', len(cycles), 'modules', len(manifest))

if __name__ == '__main__':
    main()
