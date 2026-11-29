#!/usr/bin/env python3
"""Rebuild a Raw40 E0 child from a compressed, frozen certificate recipe.

Recipe assignments partition every open canonical enumeration leaf. All
certificate generation is untrusted; the Lean audit establishes the bound.
"""
import base64
import gzip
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

def prepare(family, child):
    assert family in ('0LE', '1LE') and re.fullmatch('[01][LR][A-F]', child)
    stem = 'Raw40A' + family + 'E0' + child
    compressed = ROOT / f'e0-{family}-{child}-recipe.json.gz.b64'
    plain = ROOT / f'e0-{family}-{child}-recipe.json'
    spec = json.loads(gzip.decompress(base64.b64decode(compressed.read_text()))) if compressed.exists() else json.loads(plain.read_text())
    bundle = ROOT / f'e0-{family}-{child}-proofs.json.gz.b64'
    if bundle.exists():
        expected = {
            'Raw40E0Double.lean': 'aee3642b3d5a325c2c9cb1d2a5e6d1155f78a7cc3d6ca9db3c1de372234cffd1',
            'Raw40E0Linear.lean': 'e6e3c67e03e3c4ee911f54d968280a8aead59f8fb18d597fb1388e52d287789f',
            'Raw40E0Pattern37.lean': 'fdfc5f458974aaa0a6a07e66fc6d4a92240e8f0b8799cb27a7cc5e196fb7de3f',
        }
        sources = json.loads(gzip.decompress(base64.b64decode(bundle.read_text())))
        assert set(sources) == set(expected)
        for name, source in sources.items():
            data = source.encode('utf-8')
            assert hashlib.sha256(data).hexdigest() == expected[name], name
            (ROOT / name).write_bytes(data)
    assert spec['parent'] == f'1RB{family}_1RC---_0RD---_1LD1LA_{child}---_------'
    out = ROOT / 'e0' / family / child
    out.mkdir(parents=True, exist_ok=True)
    exe = out / 'enumerate_canon'
    subprocess.run(['g++', '-std=c++20', '-O3', str(ROOT / 'enumerate_canon.cpp'),
                    '-o', str(exe)], check=True)
    run = subprocess.run([str(exe), spec['parent']], cwd=out, check=True,
                         text=True, capture_output=True)
    (out / 'enum.log').write_text(run.stdout)
    assert int(re.search(r'maxscore=(\d+)', run.stdout)[1]) <= spec['bound']
    for name, key in [('open.txt', 'open_sha256'), ('tree.json', 'tree_sha256')]:
        assert hashlib.sha256((out / name).read_bytes()).hexdigest() == spec[key]
    opens = (out / 'open.txt').read_text().splitlines()
    assert len(opens) == len(set(opens)) == spec['opens']
    # The historical 0RF recipe has nine expensive compact-lag witnesses.
    # Substitute original-source inductive certificates only after the
    # frozen enumeration hashes and literal table identities are checked.
    if (family, child) == ('0LE', '0RF'):
        replacements = {
            2588: '1RB0LE_1RC0LF_0RD---_1LD1LA_0RF0LE_1LE1RA',
            2590: '1RB0LE_1RC1RB_0RD---_1LD1LA_0RF0LE_1LE1RA',
            2751: '1RB0LE_1RC1LF_0RD---_1LD1LA_0RF0LE_1RA1RF',
            2765: '1RB0LE_1RC1RF_0RD---_1LD1LA_0RF0LE_1RA0LA',
            2766: '1RB0LE_1RC1RF_0RD---_1LD1LA_0RF0LE_1RA0LE',
            2767: '1RB0LE_1RC1RF_0RD---_1LD1LA_0RF0LE_1RA0RD',
            2768: '1RB0LE_1RC1RF_0RD---_1LD1LA_0RF0LE_1RA1RB',
            2769: '1RB0LE_1RC1RF_0RD---_1LD1LA_0RF0LE_1RA1RF',
            2912: '1RB0LE_1RC1RF_0RD0LD_1LD1LA_0RF1RB_1RA---',
        }
        old = [i for _, rs in spec['compactGroups'] for i in expand(rs)]
        assert len(old) == 100 and set(replacements) <= set(old)
        for i, table in replacements.items():
            assert opens[i] == table
        spec['compactGroups'] = [
            [params, ','.join(str(i) for i in expand(rs) if i not in replacements)]
            for params, rs in spec['compactGroups']
            if any(i not in replacements for i in expand(rs))
        ]
        spec['proofs'] += [
            dict(id=i, table=table, namespace=f'BB6.Agent19Raw40.{"E0RFTriple" if i in (2588, 2590) else "E0RF2912" if i == 2912 else "E0RFFive"}.M{i}')
            for i, table in replacements.items()
        ]
        spec['modules'].extend(['Raw40E0RFTriple', 'Raw40E0RFFive', 'Raw40E0RF2912'])
        assert sum(len(list(expand(rs))) for _, rs in spec['compactGroups']) == 91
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
    ns = 'BB6.Agent19Raw40.' + stem + 'Compact'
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
            mod = stem + 'CompactM' + str(i)
            body = emit(i, table, *record['dfa'], [record['states'], record['edges']])
            (ROOT / (mod + '.lean')).write_text(
                'import FastBiDFA\nset_option maxRecDepth 100000\n'
                'set_option maxHeartbeats 0\nnamespace ' + ns + '\n'
                'open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent1NGram BB6.Agent32FastBiDFA\n'
                + body + '\nend ' + ns + '\n')
            mods.append((i, mod))
            proven[table] = ns + '.M' + str(i)
    imports = list(spec.get('modules', []))
    if mods:
        mod = stem + 'Compact'
        (ROOT / (mod + '.lean')).write_text(
            ''.join('import ' + m + '\n' for _, m in sorted(mods)))
        imports.append(mod)
    for v in spec.get('proofs', []):
        proven[claim(v['id'], v['table'])] = v['namespace']
    for v in spec.get('cycles', []):
        table = claim(v['id'], v['table'])
        direction = 'R' if v['right'] else 'L'
        cycles.append(f"{table} {v['entry']} {v['period']} {direction} {v['boundary']}\n")
    late = []
    for v in spec.get('late', []):
        table = claim(v['id'], v['table'])
        assert table.count('---') == 1 and table.replace('_', '')[3*v['slot']:3*v['slot']+3] == '---'
        assert v['n'] + 1 + v['delay'] <= spec['bound']
        late.append(f"{table} {v['n']} {v['slot']}\n")
    assert ids == set(range(len(opens))), sorted(set(range(len(opens))) - ids)
    (out / 'far5.txt').write_text(''.join(f'{i} {code}\n' for i, code in sorted(far.items())))
    (out / 'proven.txt').write_text(''.join(f'{t} {ns}\n' for t, ns in proven.items()))
    (out / 'cycles.txt').write_text(''.join(cycles))
    (out / 'late.txt').write_text(''.join(late))
    env = dict(os.environ, RAW40_PROOF_IMPORTS=' '.join(imports))
    subprocess.run([sys.executable, str(ROOT / 'certify_modular.py'), str(out),
                    str(out / 'shards'), spec['parent'], str(spec['bound']),
                    stem, '96', '400'], env=env, check=True)
    manifest = json.loads((out / 'shards' / 'manifest.json').read_text())
    for module, _deps in manifest:
        shutil.copy2(out / 'shards' / (module + '.lean'), ROOT / (module + '.lean'))
    print(family, child, 'open', len(opens), 'FAR', len(far), 'compact', len(mods),
          'analytic', len(spec.get('proofs', [])), 'cycles', len(cycles),
          'late', len(late), 'modules', len(manifest))

if __name__ == '__main__':
    prepare(*sys.argv[1:])
