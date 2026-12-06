#!/usr/bin/env python3
"""Dependency-DAG scheduling for the existing trust-level-zero KernelStage replay.

Only scheduling changes: stage_relocate still authenticates the collision plan and
selects the declarations, and KernelStage still checks all selected declarations.
A stage imports its actual affected predecessor stages and unaffected imports.
"""
from __future__ import annotations

from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def sha(path: Path) -> str:
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def write_report(work: Path, report: dict) -> None:
    tmp = work / 'report.json.tmp'
    tmp.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
    os.replace(tmp, work / 'report.json')


def write_lines(path: Path, lines) -> None:
    path.write_text(''.join(f'{line}\n' for line in lines))


def plan_chunks(order: list[str], index: dict, affected: set[str],
                prefix: str, chunk_size: int, legacy_prefix=()) -> list[dict]:
    """Layer the remaining affected import DAG into bounded independent groups.

    Any authenticated prefix of the old sequential schedule is retained verbatim.
    Its stages already import every earlier legacy stage, so a new group needs
    only the greatest directly required legacy stage. New layers are independent
    within a depth; no artificial edge is added between siblings.
    """
    if chunk_size < 1:
        raise ValueError('chunk_size must be >= 1')
    if not affected or not affected <= set(order):
        raise ValueError('invalid affected cone')
    affected_order = [m for m in order if m in affected]
    groups = [list(g) for g in legacy_prefix]
    old_count = len(groups)
    old_order = [m for g in groups for m in g]
    if any(not g for g in groups) or old_order != affected_order[:len(old_order)]:
        raise ValueError('legacy groups must form an exact topological prefix')
    old_set = set(old_order)
    depth: dict[str, int] = {}
    layers: dict[int, list[str]] = defaultdict(list)
    for m in affected_order[len(old_order):]:
        depth[m] = 1 + max((depth[d] for d in index[m]['imports']
                            if d in affected and d not in old_set), default=-1)
        layers[depth[m]].append(m)
    for _, layer in sorted(layers.items()):
        groups.extend(layer[i:i + chunk_size] for i in range(0, len(layer), chunk_size))
    owner = {m: i for i, g in enumerate(groups) for m in g}
    if len(owner) != len(affected_order):
        raise ValueError('duplicate affected module')
    names = [f'{prefix}Chunk{i:04d}' for i in range(len(groups))]
    stages = []
    for i, group in enumerate(groups):
        if i < old_count:
            dep_ids = [i - 1] if i else []
        else:
            direct = {owner[d] for m in group for d in index[m]['imports']
                      if d in affected and owner[d] != i}
            old_deps = {d for d in direct if d < old_count}
            if old_deps:
                direct = (direct - old_deps) | {max(old_deps)}
            dep_ids = sorted(direct)
        if any(d >= i for d in dep_ids):
            raise ValueError('non-topological stage dependency')
        imports = [names[d] for d in dep_ids] + list(dict.fromkeys(
            d for m in group for d in index[m]['imports'] if d not in affected))
        stages.append({'stage': names[i], 'source_modules': group,
                       'dependencies': [names[d] for d in dep_ids],
                       'imports': list(dict.fromkeys(imports))})
    return stages


def replay_dag_plan(*, producer_files, base, work, report, output, names,
                    root_module, prefix, tool, chunk_size=64, jobs=1,
                    resume_from=None, object_installer=shutil.copy2,
                    space_gate=None):
    if jobs < 1:
        raise ValueError('jobs must be >= 1')
    base, work, output = map(Path, (base, work, output))
    files = {Path(p).stem: Path(p).resolve() for p in producer_files}
    index = {Path(e['path']).stem: e for e in map(json.loads,
        (work / 'module-index.jsonl').read_text().splitlines())}
    order: list[str] = []
    seen: set[str] = set()
    def visit(m):
        if m in seen or m not in index:
            return
        seen.add(m)
        for d in index[m]['imports']:
            visit(d)
        order.append(m)
    visit(root_module)
    affected = {Path(p).stem for p in
                (work / 'affected-objects.txt').read_text().splitlines() if p}
    prior = None
    legacy_count = 0
    prior_dag = False
    if resume_from is not None:
        resume = Path(resume_from).resolve()
        prior = json.loads((resume / 'report.json').read_text())
        prior_dag = prior.get('mode') == 'dag-chunked-lean-replay'
        legacy_count = prior['legacy_prefix_count'] if prior_dag else len(prior.get('chunks', []))
        if not 0 <= legacy_count <= len(prior.get('chunks', [])):
            raise ValueError('invalid legacy prefix length')
    legacy_prefix = [] if prior is None else [r['source_modules'] for r in prior['chunks'][:legacy_count]]
    stages = plan_chunks(order, index, affected, prefix, chunk_size, legacy_prefix)
    stage_map = {s['stage']: s for s in stages}
    root_stage = next(s['stage'] for s in stages if root_module in s['source_modules'])
    ancestors = {}
    for s in stages:
        ds = s['dependencies']
        ancestors[s['stage']] = set(ds).union(*(ancestors[d] for d in ds))
    if ancestors[root_stage] | {root_stage} != set(stage_map):
        raise ValueError('root stage does not cover the planned import cone')

    copied = []
    for m in order:
        if m not in affected and not (base / (m + '.olean')).is_file():
            dest = output / files[m].name
            if space_gate:
                space_gate(output, prefix + ' before unaffected object install')
            object_installer(files[m], dest)
            copied.append(dest.name)
    report.update(mode='dag-chunked-lean-replay', chunk_size=chunk_size,
                  chunk_plan=stages, legacy_prefix_count=legacy_count,
                  complete=False, staged_root=None,
                  unchanged_objects_copied=copied,
                  stage_ancestor_sum=sum(map(len, ancestors.values())),
                  affected_import_module_incidences=sum(
                      sum(len(stage_map[d]['source_modules']) for d in an)
                      for an in ancestors.values()))
    records: dict[str, dict] = {}
    if prior is not None:
        stable = ('root_module', 'prefix', 'root_names', 'source_modules',
                  'affected_modules', 'selected_declarations', 'collisions',
                  'kernel_comparison')
        if prior_dag:
            stable += ('mode', 'chunk_size', 'chunk_plan', 'legacy_prefix_count')
        for k in stable:
            if prior.get(k) != report.get(k):
                raise ValueError('resume plan mismatch at ' + k)
        resumed_objects = []
        for record in prior.get('chunks', []):
            stage = record['stage']
            if stage not in stage_map or stage in records:
                raise ValueError('unknown or repeated stage ' + stage)
            s = stage_map[stage]
            if record['source_modules'] != s['source_modules']:
                raise ValueError('resume stage source mismatch at ' + stage)
            if prior_dag and any(record[k] != s[k] for k in ('dependencies', 'imports')):
                raise ValueError('resume stage identity mismatch at ' + stage)
            if record['module_count'] != len(s['source_modules']):
                raise ValueError('resume stage count mismatch at ' + stage)
            obj = resume / 'objects' / (stage + '.olean')
            if sha(obj) != record['olean_sha256']:
                raise ValueError('resume object hash mismatch at ' + stage)
            object_installer(obj, output / obj.name)
            resumed_objects.append(obj)
            records[stage] = dict(record, dependencies=s['dependencies'], imports=s['imports'])
        for stage in records:
            if not set(stage_map[stage]['dependencies']) <= records.keys():
                raise ValueError('resume is not dependency-closed at ' + stage)
        if resumed_objects:
            obj_list = work / 'resumed-objects.txt'
            write_lines(obj_list, resumed_objects)
            raw = subprocess.check_output([str(tool), 'index', str(obj_list)], text=True)
            headers = {Path(e['path']).stem: e['imports'] for e in map(json.loads, raw.splitlines())}
            if set(headers) != records.keys():
                raise ValueError('resumed object header set mismatch')
            for stage, imports in headers.items():
                if imports != stage_map[stage]['imports']:
                    raise ValueError('resumed object import mismatch at ' + stage)
                # Preserve the exact descriptors required to export resumed stages.
                write_lines(work / (stage + '.imports.txt'), imports)
                write_lines(work / (stage + '.objects.txt'),
                            [files[m] for m in stage_map[stage]['source_modules']])

    def checkpoint():
        report['chunks'] = [records[s['stage']] for s in stages if s['stage'] in records]
        write_report(work, report)
    checkpoint()
    sysroot = subprocess.check_output(['lean', '--print-prefix'], text=True).strip()
    env = dict(os.environ, LEAN_SYSROOT=sysroot,
               LEAN_PATH=os.pathsep.join([str(output), str(base)]))

    def run(s: dict):
        stage = s['stage']
        if space_gate:
            space_gate(output, prefix + ' before replay ' + stage)
        imports_file = work / (stage + '.imports.txt')
        objects_file = work / (stage + '.objects.txt')
        write_lines(imports_file, s['imports'])
        write_lines(objects_file, [files[m] for m in s['source_modules']])
        dest = output / (stage + '.olean')
        log = work / (stage + '.log')
        with log.open('w') as f:
            p = subprocess.run([str(tool), str(imports_file), str(work / 'relocation.txt'),
                                str(objects_file), stage, prefix, str(dest)],
                               env=env, stdout=f, stderr=subprocess.STDOUT)
        msg = log.read_text(errors='replace')
        if p.returncode != 0 or not dest.is_file() or 'PASS: saved' not in msg:
            raise RuntimeError('kernel replay failed at ' + stage + ': ' + msg[-3500:])
        return dict(s, module_count=len(s['source_modules']),
                    olean_sha256=sha(dest), log_tail=msg.strip().splitlines()[-1])

    pending = set(stage_map) - records.keys()
    active = {}
    failures = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or active:
            if not failures:
                ready = [s for s in stages if s['stage'] in pending and
                         set(s['dependencies']) <= records.keys()]
                for s in ready[:jobs - len(active)]:
                    stage = s['stage']
                    pending.remove(stage)
                    active[pool.submit(run, s)] = stage
            if not active:
                if failures:
                    break
                raise RuntimeError('affected stage DAG stalled')
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for f in done:
                stage = active.pop(f)
                try:
                    records[stage] = f.result()
                except Exception as e:
                    failures.append((stage, e))
                else:
                    checkpoint()
                    print(stage, records[stage]['log_tail'], flush=True)
    if failures:
        raise RuntimeError(f'{len(failures)} replay stage(s) failed') from failures[0][1]
    if len(records) != len(stages):
        raise RuntimeError('incomplete stage DAG')
    report.update(staged_root=root_stage, complete=True)
    checkpoint()
    return report, output, names


def relocate_dag_chunked(*, producer_files, base, work, root_module, root_names,
                         prefix, tool, comparator=None, comparator_batch=None,
                         allow_compatible=False, chunk_size=64, jobs=1,
                         resume_from=None, object_installer=shutil.copy2,
                         space_gate=None):
    """Use the original planner, then replay independent dependency chunks."""
    kernel_slice = Path(__file__).resolve().parent.parent / 'agent32-raw59' / 'kernel-slice'
    sys.path.insert(0, str(kernel_slice))
    from stage_relocate import relocate
    producer_files = [Path(p).resolve() for p in producer_files]
    base, work = Path(base).resolve(), Path(work).resolve()
    report, output, names = relocate(
        producer_files=producer_files, base=base, work=work,
        root_module=root_module, root_names=root_names, prefix=prefix, tool=tool,
        comparator=comparator, comparator_batch=comparator_batch,
        allow_compatible=allow_compatible, plan_only=True,
        object_installer=object_installer)
    if report.get('mode') == 'authenticated-original-compatible-link':
        return report, output, names
    return replay_dag_plan(producer_files=producer_files, base=base, work=work,
                           report=report, output=output, names=names,
                           root_module=root_module, prefix=prefix, tool=tool,
                           chunk_size=chunk_size, jobs=jobs, resume_from=resume_from,
                           object_installer=object_installer, space_gate=space_gate)
