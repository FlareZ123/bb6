#!/usr/bin/env python3
"""Prepare and merge the one missing ZeroLF root13 child proof.

Only generated sources from the pinned split-source artifact are modified.
The actual theorem bodies and all pre-existing certificate terms stay intact.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil

ROOT = 'ZLFRoot13_14'
HEAVY = 'ZLF13Batch0122'
PREFIX = 'raw139-e0-zeroLF-root13-child14-part-'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def graph(directory):
    return {p.stem: set(re.findall(r'^import (\w+)\s*$', p.read_text(), re.M))
            for p in directory.glob('*.lean')}

def closure(g, names):
    done = set()
    todo = list(names)
    while todo:
        m = todo.pop()
        if m in done or m not in g:
            continue
        done.add(m)
        todo.extend(g[m] - done)
    return done

def split_heavy(directory):
    g = graph(directory)
    own = closure(g, [ROOT])
    siblings = closure(g, [f'ZLFRoot13_{i}' for i in range(24) if i != 14])
    assert HEAVY in own and HEAVY not in siblings, 'heavy batch not exclusive to child14'
    path = directory / (HEAVY + '.lean')
    original = path.read_text()
    # The exact generator emits one repeated option/namespace header per
    # declaration group. No proof text is rewritten or dropped.
    matches = list(re.finditer(r'^set_option maxRecDepth 1000000\n', original, re.M))
    assert matches, 'expected generated batch header'
    imports = original[:matches[0].start()]
    assert all(re.fullmatch(r'import \w+', l) for l in imports.splitlines() if l)
    starts = [m.start() for m in matches] + [len(original)]
    sections = [original[a:b] for a, b in zip(starts, starts[1:])]
    assert all(s.rstrip().endswith('end BB6.Agent14E0LFParent') for s in sections)
    # If the batch has only one group, preserve its name and source bytes.
    if len(sections) == 1:
        return {}
    original_hash = sha(path)
    patches = {}
    prev = None
    for i, section in enumerate(sections):
        name = f'{HEAVY}Part{i:03d}'
        dest = directory / (name + '.lean')
        assert not dest.exists(), name
        dest.write_text(imports + (f'import {prev}\n' if prev else '') + section)
        patches[name] = sha(dest)
        prev = name
    path.write_text(f'import {prev}\n')
    patches[HEAVY] = sha(path)
    print(f'Split {HEAVY} ({original_hash}) into {len(sections)} unchanged declaration groups', flush=True)
    return patches

def plan(work, count):
    directory = work / 'imports'
    patches = split_heavy(directory)
    core = json.loads((work / 'core.json').read_text())
    cached = {e['module'] for e in core['modules']}
    g = graph(directory)
    needed = closure(g, [ROOT]) - cached
    # Partition only the generated closure; dependencies outside the source
    # artifact are resolved by the normal strict Lean closure compiler.
    weights = {m: max(1, (directory / (m + '.lean')).stat().st_size) for m in needed}
    sub = {m: closure(g, [m]) & needed for m in needed}
    def cost(s):
        return sum(weights[m] for m in s)
    # Keep the final root and expensive common joins in the final job;
    # independently compile a balanced cut of the lower proof graph.
    frontier = {ROOT}
    goal = max(1, (cost(needed) + count - 1) // count)
    while True:
        options = [m for m in frontier if g[m] & needed and (m == ROOT or cost(sub[m]) > goal)]
        if not options:
            break
        m = max(options, key=lambda x: (cost(sub[x]), x))
        frontier.remove(m)
        frontier.update(g[m] & needed)
        # Remove roots already imported by another frontier module.
        frontier = {x for x in frontier if not any(x != y and x in sub[y] for y in frontier)}
    assert ROOT not in frontier and frontier
    groups = [[] for _ in range(count)]
    group_closures = [set() for _ in range(count)]
    for m in sorted(frontier, key=lambda x: (-cost(sub[x]), x)):
        i = min(range(count), key=lambda j: (cost(group_closures[j] | sub[m]), j))
        groups[i].append(m)
        group_closures[i].update(sub[m])
    groups = [sorted(group) for group in groups if group]
    covered = set().union(*(sub[m] for group in groups for m in group))
    assert covered <= needed and ROOT not in covered
    result = {'root': ROOT, 'groups': groups, 'patches': patches,
              'generated_closure': sorted(needed), 'final_modules': sorted(needed-covered),
              'part_source_hashes': {m: sha(directory / (m+'.lean')) for m in needed}}
    path = work / 'child14-plan.json'
    path.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps({'parts': len(groups), 'generated_modules': len(needed),
                      'final_modules': sorted(needed-covered),
                      'part_weights': [cost(set().union(*(sub[m] for m in group))) for group in groups]}))
    return result

def verify_plan(work, plan_path):
    result = json.loads(plan_path.read_text())
    assert result['root'] == ROOT
    for m, h in result['part_source_hashes'].items():
        assert sha(work / 'imports' / (m+'.lean')) == h, m
    return result

def merge(work, plan_path):
    p = verify_plan(work, plan_path)
    core = json.loads((work / 'core.json').read_text())
    out = work / 'child14-merged'
    build = out / 'build'
    build.mkdir(parents=True, exist_ok=True)
    modules = {}
    revisions = set()
    def ingest(manifest, objects):
        assert manifest['lean_version'] == core['lean_version']
        assert manifest['lean_binary']['sha256'] == core['lean_binary']['sha256']
        revisions.update(manifest.get('source_revisions', [manifest['proof_source_revision']]))
        for e in manifest['modules']:
            name = e['module']
            src = objects / e['olean_path']
            assert src.is_file() and sha(src) == e['olean_sha256'], name
            if name in modules:
                assert modules[name]['module_identity_sha256'] == e['module_identity_sha256'], name
                continue
            modules[name] = e
            dst = build / e['olean_path']
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst)
    ingest(core, work / 'core')
    for i, group in enumerate(p['groups']):
        part = work / 'parts' / (PREFIX + str(i))
        m = json.loads((part / 'manifest.json').read_text())
        assert sorted(e['module'] for e in m['roots']) == sorted(group), i
        assert all(e['source_sha256'] == p['part_source_hashes'][e['module']] for e in m['roots']), i
        assert m['claim']['weighted_bound'] == 19007, i
        ingest(m, part / 'build')
    merged = dict(core, modules=list(modules.values()), module_count=len(modules), source_revisions=sorted(revisions))
    (out / 'manifest.json').write_text(json.dumps(merged, indent=2) + '\n')
    print('Merged', len(modules), 'identity-checked modules')

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('command', choices=['plan', 'roots', 'merge', 'patch'])
    parser.add_argument('work', type=Path)
    parser.add_argument('--count', type=int, default=6)
    parser.add_argument('--part', type=int)
    args = parser.parse_args()
    if args.command == 'plan':
        plan(args.work, args.count)
    elif args.command == 'patch':
        split_heavy(args.work / 'imports')
    elif args.command == 'roots':
        p = verify_plan(args.work, args.work / 'child14-plan.json')
        for m in p['groups'][args.part]:
            print(args.work / 'imports' / (m+'.lean'))
    else:
        merge(args.work, args.work / 'child14-plan.json')
