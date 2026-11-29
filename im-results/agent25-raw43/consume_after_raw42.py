#!/usr/bin/env python3
"""Optional Raw43 successor of a successful in-process Raw42 source gate.

The caller must have just accepted Raw42 on an authenticated Canonical37
closure using agent10-raw42-after-raw47/consume.py. Preserve its evidence
independently before invoking this stage. No new per-theorem workflow.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
A10 = HERE.parent / 'agent10-raw42-after-raw47'
A11 = HERE.parent / 'agent11-raw39'
from dag_chunked_kernel_replay import relocate_dag_chunked

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
PARENT_THEOREM = 'BB6.Agent38Raw43ParentComplete.cover'
PARENT_LITERAL = 'BB6.Agent25Raw43Parent.parent'
PARENT_CLAIM = 'BB6.Agent38Raw43ParentComplete.all_completions'
PARENT_TABLE = '1RB---_1RC---_0RD---_1LD0RB_------_------'
PARENT_BOUND = 11292
PREFIX = 'A25Raw43Slice'
COND_NS = 'BB6.Agent25Raw43AfterCanonical36Conditional'
FINAL_NS = 'BB6.Agent25Raw43Canonical35AfterRaw42'
PREDECESSOR = 'BB6.Agent10Raw42Canonical36AfterRaw47'
COND_TARGETS = [COND_NS + '.' + n for n in (
    'parent_count36', 'count35', 'removed_parent_absent', 'conditional_sound',
    'conditional_exact_at_champion')]
FINAL_TARGETS = [FINAL_NS + '.' + n for n in (
    'literal_eq_accepted_parent', 'p43_cover', 'count35', 'sound_integrated',
    'sound_at', 'exact_at_champion_score')]


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def load_raw42_consumer():
    sys.path.insert(0, str(A10))
    spec = importlib.util.spec_from_file_location('a25_predecessor_raw42', A10 / 'consume.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def authenticate_parent(raw42, run_id, artifact_dir):
    """Strictly check exact successful producer and every packaged source/object."""
    api = raw42.a29.raw47.c.a68.api_json
    endpoint = f'repos/FlareZ123/bb6/actions/runs/{run_id}'
    run = api(endpoint)
    assert run['status'] == 'completed' and run['conclusion'] == 'success', run
    assert run['path'] == '.github/workflows/agent10-four-hole.yml', run['path']
    artifacts = [a for a in api(endpoint + '/artifacts')['artifacts']
                 if a['name'] == 'raw43-parent-complete-proof' and not a['expired']]
    assert len(artifacts) == 1, artifacts
    manifest_path = artifact_dir / 'manifest.json'
    manifest = json.loads(manifest_path.read_text())
    assert manifest['schema_version'] == 1
    assert manifest['proof_source_revision'] == run['head_sha']
    assert manifest['workflow']['workflow_head_sha'] == run['head_sha']
    assert str(manifest['workflow']['run_id']) == str(run_id)
    assert manifest['artifact_name'] == artifacts[0]['name']
    assert manifest['claim'] == {
        'theorem': PARENT_CLAIM, 'parent_table': PARENT_TABLE,
        'weighted_bound': PARENT_BOUND}
    assert manifest['lean_version'].startswith('Lean (version 4.36.0-rc2')
    assert any(root['module'] == 'Raw43ParentComplete' for root in manifest['roots'])
    modules = manifest['modules']
    names = {m['module'] for m in modules}
    assert len(names) == len(modules) == manifest['module_count']
    assert 'Raw43ParentComplete' in names
    objects = []
    for m in modules:
        rel = Path(m['olean_path'])
        assert not rel.is_absolute() and '..' not in rel.parts
        obj = artifact_dir / rel
        assert obj.is_file() and sha(obj) == m['olean_sha256'], m['module']
        src = obj.with_suffix('.lean')
        assert src.is_file() and sha(src) == m['source_sha256'], m['module']
        objects.append(obj)
    return {
        'run_id': run_id, 'head_sha': run['head_sha'],
        'artifact_id': artifacts[0]['id'], 'artifact_name': artifacts[0]['name'],
        'artifact_digest': artifacts[0].get('digest'),
        'manifest_sha256': sha(manifest_path), 'module_count': len(modules),
        'theorem': PARENT_THEOREM, 'parent_table': PARENT_TABLE,
        'weighted_bound': PARENT_BOUND}, objects


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--raw42-work', type=Path, required=True)
    p.add_argument('--raw43-run-id', type=int, required=True)
    p.add_argument('--raw43-artifact-dir', type=Path, required=True)
    p.add_argument('--work', type=Path, required=True)
    p.add_argument('--chunk-size', type=int, default=64)
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--resume-from', type=Path)
    a = p.parse_args()
    raw42 = load_raw42_consumer()
    work = a.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    evidence = work / 'evidence'
    evidence.mkdir()

    # This interface is deliberately in-process: never substitute an unverified
    # downloaded root for the successful preceding source-check closure.
    predecessor_file = a.raw42_work / 'evidence/canonical36-raw42-after-raw47.json'
    predecessor = json.loads(predecessor_file.read_text())
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=REPO,
                                       text=True).strip()
    assert predecessor['source_revision'] == revision
    assert predecessor['previous_residual_count'] == 37
    assert predecessor['remaining_residual_count'] == 36
    assert predecessor['exact_at_champion_score'] == PREDECESSOR + '.exact_at_champion_score'
    assert PREDECESSOR + '.sound_integrated' in predecessor['axioms']
    assert all(set(ax) <= ALLOWED for ax in predecessor['axioms'].values())
    # Raw42 direct predecessor mode stores the linked objects in the downloaded
    # canonical37 closure; fallback mode stores them beneath raw42-work.
    linked_candidates = list(a.raw42_work.rglob('Raw42Canonical36AfterRaw47.olean'))
    if not linked_candidates:
        # Explicitly pass the verified linked directory via environment-independent
        # marker written by the enclosing successful Raw42 gate.
        marker = a.raw42_work / 'linked-path.txt'
        if marker.is_file():
            linked_candidates = [Path(marker.read_text().strip()) /
                                 'Raw42Canonical36AfterRaw47.olean']
    assert len(linked_candidates) == 1, linked_candidates
    linked_root = linked_candidates[0]
    assert linked_root.is_file() and sha(linked_root) == predecessor['root_sha256']
    linked = linked_root.parent
    receipt, producer_objects = authenticate_parent(
        raw42, a.raw43_run_id, a.raw43_artifact_dir.resolve())
    check = raw42.a29.raw39.source_check
    cond_root, cond_profiles = check(HERE / 'Raw43AfterCanonical36Conditional.lean',
                                     linked, evidence, COND_TARGETS)
    tool = raw42.a29.raw39.compile_stage_kernel(work, linked)
    report, objects, _ = relocate_dag_chunked(
        producer_files=producer_objects, base=linked,
        work=work / 'raw43-kernel-replay', root_module='Raw43ParentComplete',
        root_names=[PARENT_THEOREM, PARENT_LITERAL], prefix=PREFIX, tool=tool,
        comparator_batch=A11 / 'CompareKernelImportsBatch.lean',
        allow_compatible=True, chunk_size=a.chunk_size, jobs=a.jobs,
        resume_from=a.resume_from)
    assert report['complete']
    for obj in sorted(objects.rglob('*.olean')):
        dest = linked / obj.relative_to(objects)
        dest.parent.mkdir(parents=True, exist_ok=True)
        if dest.exists():
            assert sha(dest) == sha(obj), dest
        else:
            shutil.copy2(obj, dest)

    bridge = work / 'Raw43KernelBridge.lean'
    parent_name = report['root_names'][PARENT_LITERAL]
    cover_name = report['root_names'][PARENT_THEOREM]
    assert re.fullmatch(r'[A-Za-z0-9_.]+', report['staged_root'])
    bridge.write_text(f"""import {report['staged_root']}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent25Raw43KernelBridge
open BB6Coverage BB6.Agent13BlankDelay
abbrev parent : PartialMachine := {parent_name}
theorem cover : Cover (WeightedBound 6766859) parent := by
  have hSmall : Cover (WeightedBound {PARENT_BOUND}) parent := {cover_name}
  refine Cover.leaf parent ?_
  intro m hm k d hk hd
  exact Nat.le_trans (hSmall.sound m hm k d hk hd) (by decide)
#print axioms cover
end BB6.Agent25Raw43KernelBridge
""")
    bridge_root, bridge_profiles = check(
        bridge, linked, evidence, ['BB6.Agent25Raw43KernelBridge.cover'])
    root, profiles = check(HERE / 'Raw43Canonical35AfterRaw42.lean',
                           linked, evidence, FINAL_TARGETS)
    result = {
        'status': 'source-accepted Raw43 successor of integrated Raw42 Canonical36',
        'source_revision': revision,
        'previous_residual_count': 36, 'remaining_residual_count': 35,
        'raw42_predecessor_sha256': sha(predecessor_file),
        'raw43_parent': receipt, 'transport': report,
        'conditional_root_sha256': sha(cond_root),
        'bridge_root_sha256': sha(bridge_root),
        'root_olean_sha256': sha(root),
        'exact_at_champion_score': FINAL_NS + '.exact_at_champion_score',
        'axioms': {**cond_profiles, **bridge_profiles, **profiles},
    }
    assert all(set(ax) <= ALLOWED for ax in result['axioms'].values())
    (evidence / 'canonical35-raw43-after-raw42.json').write_text(
        json.dumps(result, indent=2, sort_keys=True) + '\n')
    print('PASS: integrated Raw42 + Raw43; 35 Covers remain', flush=True)


if __name__ == '__main__':
    main()
