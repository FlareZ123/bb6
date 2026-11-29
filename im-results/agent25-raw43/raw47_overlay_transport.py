#!/usr/bin/env python3
"""Opt-in Raw47 transport preserving authenticated predecessor objects.

Use only after the existing in-process Canonical38 source gate. The Raw47
producer is restored with its exact build sources so the resulting closure
can be exported without a source search through historical generator outputs.
No relocation or replay is claimed. The original final global theorem still
has to pass its ordinary source/axiom gate in the returned overlay.
"""
from __future__ import annotations

import json
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import zipfile

from sweep_extension_link import build_sweep_extension_overlay, sha

RUN = 46068688341
HEAD = '5bd193066b82be12e3fa5e1e74477a3ff3ca5193'
ARTIFACT = 15232511020
DIGEST = 'bfb3faae9359044ae0ebf1c233ec23f68d63cfee18e19dfb8db8cd584ca479c8'
TABLE = '1RB---_1RC---_0RD---_1LD0RC_------_------'
THEOREM = 'BB6.Agent50Raw47Complete.cover'
ROOT = 'Raw47Complete'
BOUND = 143977
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def save(path, doc):
    path.write_text(json.dumps(doc, indent=2, sort_keys=True) + '\n')


def extract_build(archive, dest, manifest):
    """Recover exactly the accepted build copies, never arbitrary ZIP paths."""
    root = dest / 'objects'
    sources = dest / 'sources'
    root.mkdir()
    sources.mkdir()
    rows = manifest['modules']
    names = {m['module'] for m in rows}
    assert len(names) == len(rows) == manifest['module_count']
    assert ROOT in names
    with zipfile.ZipFile(archive) as z:
        entries = z.namelist()
        assert len(entries) == len(set(entries)), 'duplicate ZIP member'
        manifests = [p for p in entries if PurePosixPath(p).name == 'manifest.json'
                     and json.loads(z.read(p)) == manifest]
        assert len(manifests) == 1, manifests
        parent = PurePosixPath(manifests[0]).parent
        for m in rows:
            name = m['module']
            assert name and name.replace('_', '').isalnum(), name
            assert m['olean_path'] == name + '.olean', m
            for suffix, target, key in (
                ('.olean', root, 'olean_sha256'),
                ('.lean', sources, 'source_sha256'),
            ):
                filename = name + suffix
                path = target / filename
                member = str(parent / 'build' / filename)
                with z.open(member) as src, path.open('xb') as out:
                    shutil.copyfileobj(src, out)
                assert sha(path) == m[key], (name, key)
    return root, sources


def restore(run_id, work, evidence, api_json):
    assert run_id == RUN
    endpoint = f'repos/FlareZ123/bb6/actions/runs/{run_id}'
    run = api_json(endpoint)
    assert run['status'] == 'completed' and run['conclusion'] == 'success'
    assert run['head_sha'] == HEAD
    artifacts = [x for x in api_json(endpoint + '/artifacts')['artifacts']
                 if x['id'] == ARTIFACT and not x['expired']]
    assert len(artifacts) == 1
    item = artifacts[0]
    assert item['name'] == 'raw47-lifted1212'
    assert item['digest'] == 'sha256:' + DIGEST
    archive = work / 'raw47.zip'
    with archive.open('xb') as f:
        subprocess.run(['gh', 'api', f'repos/FlareZ123/bb6/actions/artifacts/{ARTIFACT}/zip'],
                       stdout=f, check=True)
    assert sha(archive) == DIGEST
    with zipfile.ZipFile(archive) as z:
        candidates = [json.loads(z.read(p)) for p in z.namelist()
                      if PurePosixPath(p).name == 'manifest.json']
    selected = [m for m in candidates if (m.get('claim') or {}).get('theorem') == THEOREM]
    assert len(selected) == 1
    manifest = selected[0]
    assert manifest['schema_version'] == 1
    assert manifest['proof_source_revision'] == HEAD
    assert str(manifest['workflow']['run_id']) == str(RUN)
    assert manifest['workflow']['workflow_head_sha'] == HEAD
    assert manifest['artifact_name'] == item['name']
    assert manifest['claim'] == {'theorem': THEOREM, 'parent_table': TABLE,
                                 'weighted_bound': BOUND}
    assert any(m['module'] == ROOT for m in manifest['roots'])
    prefix = Path(subprocess.check_output(['lean', '--print-prefix'], text=True).strip())
    assert manifest['lean_binary']['sha256'] == sha(prefix / 'bin' / 'lean')
    objects, sources = extract_build(archive, work, manifest)
    archive.unlink()
    manifest_path = evidence / 'raw47-source-manifest.json'
    save(manifest_path, manifest)
    spec = {'label': 'raw47', 'root': ROOT, 'run_id': RUN,
            'artifact_id': ARTIFACT, 'artifact_sha256': DIGEST,
            'revision': HEAD, 'theorem': THEOREM, 'bound': BOUND, 'table': TABLE}
    return spec, manifest, objects, sources, manifest_path


def transport(*, run_id, base, work, evidence, api_json, source_check):
    parent_work = work / 'raw47-parent'
    parent_work.mkdir()
    spec, manifest, producer, sources, manifest_path = restore(
        run_id, parent_work, evidence, api_json)
    original = {p.name for p in base.glob('*.olean')}
    metadata = work / 'raw47-kernel-replay'
    metadata.mkdir()
    overlay, receipt = build_sweep_extension_overlay(
        base=base, producer_files=sorted(producer.glob('*.olean')),
        work=base / 'raw47-sweep-extension')
    extension_work = overlay.parent
    for name in ('extension-receipt.json', 'extension-check.log',
                 'exact-kernel-comparison.log', 'exact-kernel-pairs.tsv',
                 'other-objects.txt', 'other-object-sha256.tsv'):
        shutil.copy2(extension_work / name, metadata / name)
    shutil.copy2(manifest_path, metadata / 'raw47-source-manifest.json')
    selected_dir = metadata / 'selected-sources'
    selected_dir.mkdir()
    selected = {}
    for m in manifest['modules']:
        name = m['module']
        obj = name + '.olean'
        if obj in original and name != 'SweepData':
            continue
        assert sha(overlay / obj) == m['olean_sha256'], name
        shutil.copy2(sources / (name + '.lean'), selected_dir / (name + '.lean'))
        selected[name] = {k: m[k] for k in ('source_sha256', 'olean_sha256')}
    assert ROOT in selected and 'SweepData' in selected
    assert selected['SweepData']['source_sha256'] == receipt['new_source_sha256']
    report = {
        'mode': receipt['mode'], 'complete': True, 'staged_root': ROOT,
        'root_module': ROOT, 'chunks': [], 'extension': receipt,
        'extension_receipt_sha256': sha(metadata / 'extension-receipt.json'),
        'producer_manifest_sha256': sha(manifest_path),
        'selected_producer_modules': selected,
    }
    save(metadata / 'report.json', report)
    bridge_source = metadata / 'Raw47KernelBridge.lean'
    bridge_source.write_text("""import Raw47Complete
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent50Raw47Bridge
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent47CanonicalFrontier
abbrev parent : PartialMachine := BB6.Agent50Raw47Depth3Cut.parent
theorem cover_at (B : Nat) (h : 143977 ≤ B) :
    Cover (WeightedBound B) parent := by
  simpa only [parent] using
    (BB6.Agent50Raw47Complete.cover_at B h)
#print axioms cover_at
end BB6.Agent50Raw47Bridge
""")
    assert not (overlay / 'Raw47KernelBridge.olean').exists()
    bridge, profiles = source_check(bridge_source, overlay, evidence,
                                    ['BB6.Agent50Raw47Bridge.cover_at'])
    assert set(profiles['BB6.Agent50Raw47Bridge.cover_at']) <= ALLOWED
    audit = {'relocation': {'mode': receipt['mode'], 'report': report, 'root': ROOT,
                             'bridge_olean_sha256': sha(bridge),
                             'source_sha256': sha(bridge_source), 'profile': profiles}}
    shutil.rmtree(parent_work)
    return spec, overlay, audit
