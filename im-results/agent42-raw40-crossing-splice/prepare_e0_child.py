#!/usr/bin/env python3
"""Regenerate a frozen Raw40 E0 child audit; all leaves match literal tables.
This generator is untrusted: the source checker proves every branch.
"""
import json, os, re, shutil, subprocess, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parent
SHARED = ROOT.parent / 'agent19-raw40-cut'
sys.path.insert(0, str(SHARED))
sys.path.insert(0, str(ROOT.parent / 'agent32-raw59'))
from compact_ngram import compact, compact_run, compact_lag
from emit_rungram import emit, witness

def prepare(family, child):
    assert family in ('0LE', '1LE') and re.fullmatch('[01][LR][A-F]', child)
    stem = 'Raw40A' + family + 'E0' + child
    spec = json.loads((ROOT / f'e0-{family}-{child}-discovery.json').read_text())
    assert spec['parent'] == f'1RB{family}_1RC---_0RD---_1LD1LA_{child}---_------'
    assert not spec['unresolved']
    bound = spec.get('bound', spec['baseBound'])
    out = ROOT / 'e0' / family / child
    out.mkdir(parents=True, exist_ok=True)
    exe = out / 'enumerate_canon'
    subprocess.run(['g++', '-std=c++20', '-O3', str(SHARED / 'enumerate_canon.cpp'),
                    '-o', str(exe)], check=True)
    run = subprocess.run([str(exe), spec['parent']], cwd=out, check=True,
                         text=True, capture_output=True)
    (out / 'enum.log').write_text(run.stdout)
    assert int(re.search(r'maxscore=(\d+)', run.stdout)[1]) == spec['baseBound']
    stats = dict((k, int(v)) for k,v in re.findall(r'(cycle|last|open|split):(\d+)', run.stdout.splitlines()[0]))
    assert sum(stats.values()) == spec['nodes'], stats
    opens = (out / 'open.txt').read_text().splitlines()
    assert len(opens) == len(set(opens)) == spec['opens']
    ids, far, proven, mods, cycles, late = set(), {}, {}, [], [], []
    def claim(v):
        i = v['id']
        assert 0 <= i < len(opens) and i not in ids and opens[i] == v['table'], (i,v['table'])
        ids.add(i)
        return i, opens[i]
    for v in spec['far']:
        i, _ = claim(v)
        far[i] = v['code']
    ns = 'BB6.Agent19Raw40.' + stem + 'Compact'
    for v in spec['compact']:
        i, table = claim(v)
        kind, left, right = v['kind'], v['left'], v['right']
        if kind == 'n':
            rec = compact(table, [left[0], right[0]])
        elif kind == 'r':
            rec = compact_run(table, left, right)
        elif kind == 'l':
            rec = compact_lag(table, left, right)
        elif kind == 'd':
            assert len(left) % 2 == len(right) % 2 == 0
            assert left[0] == right[0] == 0
            assert all(0 <= x < len(left)//2 for x in left)
            assert all(0 <= x < len(right)//2 for x in right)
            es, ss = witness(table, left, right)
            rec = dict(dfa=[left,right], states=len(ss),
                       edges=sum(len(e) for side in es for e in side.values()))
            assert (rec['states'],rec['edges']) == (v['states'],v['edges'])
        else:
            raise ValueError(kind)
        mod = stem + 'CompactM' + str(i)
        body = emit(i, table, *rec['dfa'], [rec['states'], rec['edges']])
        (ROOT / (mod + '.lean')).write_text(
            'import FastBiDFA\nset_option maxRecDepth 100000\n'
            'set_option maxHeartbeats 0\nnamespace ' + ns + '\n'
            'open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent1NGram BB6.Agent32FastBiDFA\n'
            + body + '\nend ' + ns + '\n')
        mods.append((i,mod))
        proven[table] = ns + '.M' + str(i)
    imports = list(spec.get('modules', []))
    if mods:
        mod = stem + 'Compact'
        (ROOT / (mod + '.lean')).write_text(''.join('import ' + m + '\n' for _,m in sorted(mods)))
        imports.append(mod)
    for v in spec.get('proofs', []):
        _, table = claim(v)
        proven[table] = v['namespace']
    for v in spec.get('cycles', []):
        _, table = claim(v)
        direction = 'R' if v['right'] else 'L'
        cycles.append(f"{table} {v['entry']} {v['period']} {direction} {v['boundary']}\n")
    for v in spec.get('late', []):
        _, table = claim(v)
        assert table.count('---') == 1 and table.replace('_','')[3*v['slot']:3*v['slot']+3] == '---'
        assert v['n'] + 1 + v['delay'] <= bound
        late.append(f"{table} {v['n']} {v['slot']}\n")
    assert ids == set(range(len(opens))), sorted(set(range(len(opens))) - ids)
    (out / 'far5.txt').write_text(''.join(f'{i} {code}\n' for i,code in sorted(far.items())))
    (out / 'proven.txt').write_text(''.join(f'{t} {n}\n' for t,n in proven.items()))
    (out / 'cycles.txt').write_text(''.join(cycles))
    (out / 'late.txt').write_text(''.join(late))
    env = dict(os.environ, RAW40_PROOF_IMPORTS=' '.join(imports),
               RAW40_ACCELERATED_LAST_JSON=json.dumps(spec.get('acceleratedLast', {})))
    subprocess.run([sys.executable, str(SHARED / 'certify_modular.py'), str(out),
                    str(out / 'shards'), spec['parent'], str(bound),
                    stem, '96', '400'], env=env, check=True)
    manifest = json.loads((out / 'shards' / 'manifest.json').read_text())
    for module,_deps in manifest:
        shutil.copy2(out / 'shards' / (module + '.lean'), ROOT / (module + '.lean'))
    print(family, child, 'open', len(opens), 'FAR', len(far), 'compact', len(mods),
          'analytic', len(spec.get('proofs', [])), 'cycles', len(cycles),
          'late', len(late), 'modules', len(manifest))

if __name__ == '__main__':
    prepare(*sys.argv[1:])
