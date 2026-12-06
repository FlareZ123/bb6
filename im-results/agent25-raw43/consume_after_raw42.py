#!/usr/bin/env python3
"""Raw43 successor of an accepted Raw42 source gate.

Accept either the current in-process source gate or an independently
authenticated, receipt-pinned Canonical36 delta on the native Canonical37
base. Both modes check the exact predecessor root; remote mode reconstructs
and audits the complete additive import environment before Raw43.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
A10 = HERE.parent / 'agent10-raw42-after-raw47'
A11 = HERE.parent / 'agent11-raw39'
sys.path.insert(0, str(REPO / 'tools'))
from immutable_object_views import hardlink_object, merge_objects, require_space, allocated_inventory
from successor_delta import authenticate_remote_delta, materialize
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
    p.add_argument('--linked-dir', type=Path,
                   help='verified Canonical37 directory mutated by successful Raw42 gate')
    p.add_argument('--chunk-size', type=int, default=64)
    p.add_argument('--jobs', type=int, default=1)
    p.add_argument('--resume-from', type=Path)
    p.add_argument('--canonical36-delta-run-id', type=int)
    p.add_argument('--canonical36-delta-pin')
    p.add_argument('--canonical37-base-run-id', type=int)
    p.add_argument('--canonical37-base-dir', type=Path)
    p.add_argument('--raw42-parent-run-id', type=int)
    a = p.parse_args()
    remote = (a.canonical36_delta_run_id, a.canonical36_delta_pin,
              a.canonical37_base_run_id, a.canonical37_base_dir,
              a.raw42_parent_run_id)
    if any(remote) and (not all(remote) or a.linked_dir is None):
        p.error('remote Canonical36 requires all producer/pin/base arguments and a fresh linked directory')
    raw42 = load_raw42_consumer()
    work = a.work.resolve()
    work.mkdir(parents=True, exist_ok=False)
    evidence = work / 'evidence'
    evidence.mkdir()

    predecessor_file = a.raw42_work / 'evidence/canonical36-raw42-after-raw47.json'
    predecessor = json.loads(predecessor_file.read_text())
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=REPO,
                                       text=True).strip()
    resume_receipt = None
    if all(remote):
        from canonical37_object_closure import verify_canonical37_object
        # The independently authenticated base must be the exact same one
        # named in the older Raw42 receipt, not just another 37-parent roster.
        base_receipt, _, base = verify_canonical37_object(
            a.canonical37_base_run_id, a.canonical37_base_dir, work)
        assert predecessor['canonical37_predecessor'] == base_receipt
        assert predecessor['raw42_parent']['run_id'] == a.raw42_parent_run_id
        resume_receipt = authenticate_remote_delta(
            a.raw42_work, a.canonical36_delta_pin, a.canonical36_delta_run_id, 42,
            raw42.a29.raw47.c.a68.api_json)
        assert predecessor['source_revision'] == resume_receipt['head_sha']
        base_pin = base_receipt['manifest_sha256']
        linked = a.linked_dir.resolve()
        chain = materialize(base, base_pin, [a.raw42_work.resolve()],
                            [a.canonical36_delta_pin], linked)
        assert len(chain) == 1 and chain[0]['remaining_residual_count'] == 36
        assert chain[0]['source_receipt_sha256'] == sha(predecessor_file)
        for name in ('manifest.json', 'closure_receipt.json'):
            shutil.copy2(base / name, linked / name)
        (evidence / 'canonical36-remote-resume.json').write_text(
            json.dumps(resume_receipt, indent=2, sort_keys=True) + '\n')
        # Expose only authenticated pins after a fresh import audit.
        if 'GITHUB_OUTPUT' in os.environ:
            with open(os.environ['GITHUB_OUTPUT'], 'a') as out:
                out.write(f"base_pin={base_pin}\ndelta36_pin={a.canonical36_delta_pin}\ndelta36_run_id={a.canonical36_delta_run_id}\n")
    else:
        assert predecessor['source_revision'] == revision
    assert predecessor['previous_residual_count'] == 37
    assert predecessor['remaining_residual_count'] == 36
    assert predecessor['exact_at_champion_score'] == PREDECESSOR + '.exact_at_champion_score'
    assert PREDECESSOR + '.sound_integrated' in predecessor['axioms']
    assert all(set(ax) <= ALLOWED for ax in predecessor['axioms'].values())
    # Raw42 direct predecessor mode stores the linked objects in the downloaded
    # canonical37 closure; fallback mode stores them beneath raw42-work.
    linked_candidates = (
        [a.linked_dir.resolve() / 'Raw42Canonical36AfterRaw47.olean']
        if a.linked_dir is not None else
        list(a.raw42_work.rglob('Raw42Canonical36AfterRaw47.olean')))
    assert len(linked_candidates) == 1, linked_candidates
    linked_root = linked_candidates[0]
    assert linked_root.is_file() and sha(linked_root) == predecessor['root_sha256']
    linked = linked_root.parent
    receipt, producer_objects = authenticate_parent(
        raw42, a.raw43_run_id, a.raw43_artifact_dir.resolve())
    require_space(linked, 'Raw43 before conditional source check')
    allocated_inventory(linked, work, a.raw43_artifact_dir)
    for name in ('Raw43AfterCanonical36Conditional', 'Raw43KernelBridge',
                 'Raw43Canonical35AfterRaw42'):
        assert not (linked / (name + '.olean')).exists(), name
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
        resume_from=a.resume_from, object_installer=hardlink_object,
        space_gate=require_space)
    assert report['complete']
    require_space(linked, 'Raw43 before immutable object merge')
    merged = merge_objects(objects, linked)
    print(f'Raw43 immutable merge: {merged} object paths', flush=True)
    allocated_inventory(linked, work, a.raw43_artifact_dir)
    require_space(linked, 'Raw43 before bridge and final source checks')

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
        'raw42_remote_resume': resume_receipt,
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
