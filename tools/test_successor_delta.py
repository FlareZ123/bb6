"""Actual Lean import test with synthetic receipts; no BB6 source claim."""
import argparse
import copy
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch
from successor_delta import (STAGES, AGENT_BY_RAW, PREDECESSOR_RECEIPT_KEY,
                             RAW46_CLAIM, RAW46_MEMBERSHIP, REMOTE_WORKFLOW, REMOTE_STEPS,
                             authenticate_remote_delta, export, materialize, sha, write)

from immutable_object_views import merge_objects, digest

HERE = Path(__file__).resolve().parent


class SuccessorTest(unittest.TestCase):
    def test_four_edges_and_tamper(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            fixture = root / 'fixture-tool'
            fixture.mkdir()
            shutil.copy2(HERE / 'FixtureIndex.lean', fixture / 'FixtureIndex.lean')
            subprocess.run(['lean', '-c', 'FixtureIndex.c', 'FixtureIndex.lean'], cwd=fixture, check=True)
            subprocess.run(['leanc', '-O2', '-o', 'fixture-index', 'FixtureIndex.c'], cwd=fixture, check=True)
            repo = root / 'repo'
            linked = root / 'linked'
            linked.mkdir()
            repo.mkdir()
            subprocess.run(['git', 'init', '-q', str(repo)], check=True)
            subprocess.run(['git', '-C', str(repo), '-c', 'user.name=Fixture', '-c', 'user.email=fixture@example.invalid', 'commit', '--allow-empty', '-qm', 'fixture'], check=True)
            rev = subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip()

            def compile_src(path, module, text, dst=linked):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
                subprocess.run(['lean', '-o', str(dst / (module + '.olean')), path.name], cwd=path.parent,
                               env={**os.environ, 'LEAN_PATH': str(linked)}, check=True)

            compile_src(root / 'Base.lean', 'Base', 'def base : Nat := 37\n')
            write(linked / 'manifest.json', {'module_count': 1, 'modules': [
                {'module': 'Base', 'olean_path': 'Base.olean', 'olean_sha256': sha(linked / 'Base.olean')}]})
            base_pin = sha(linked / 'manifest.json')
            write(linked / 'closure_receipt.json', {'manifest_sha256': base_pin, 'remaining_residual_count': 37})
            pristine = root / 'pristine'
            shutil.copytree(linked, pristine)
            deltas, pins = [], []
            predecessor = 'Base'
            prev_receipt = None
            for raw in (42, 43, 49, 46):
                before, after, folder, cond, bridge, final, receipt_name = STAGES[raw]
                work = root / f'work{raw}'
                (work / 'evidence').mkdir(parents=True)
                (work / 'kernel-tool').mkdir()
                for src, dst in [('FixtureIndex.lean','KernelStage.lean'), ('FixtureIndex.c','KernelStage.c'), ('fixture-index','kernelstage')]:
                    shutil.copy2(fixture / src, work / 'kernel-tool' / dst)
                producer = root / f'producer{raw}'
                producer.mkdir()
                producer_sources = producer / 'compiled' if raw == 46 else producer
                producer_sources.mkdir(exist_ok=True)
                ordinary = f'Original{raw}'
                staged = f'Stage{raw}'
                compile_src(producer_sources / (ordinary + '.lean'), ordinary,
                            f'def orig{raw} : Nat := {raw}\n', producer_sources)
                # Stage 42 simulates a native replay descriptor; Stage 43 direct copy.
                src = producer_sources / (ordinary + '.lean')
                obj = producer_sources / (ordinary + '.olean')
                entry = {'module': ordinary, 'source_sha256': sha(src), 'olean_sha256': sha(obj)}
                mf = {'module_count': 1, 'modules': [entry]}
                if raw == 46:
                    mf.update(claim=RAW46_CLAIM, workflow={'run_id': '47368274713'})
                write(producer / 'manifest.json', mf)
                replay = work / f'raw{raw}-kernel-replay'
                replay.mkdir()
                if raw == 42:
                    (replay / "objects").mkdir()
                    compile_src(work / (staged + '.lean'), staged, 'import Base\ndef st42 : Nat := base\n', replay / "objects")
                    self.assertEqual(merge_objects(replay / "objects", linked), 1)
                    self.assertTrue((replay / "objects" / (staged + ".olean")).samefile(linked / (staged + ".olean")))
                    (replay / (staged + '.imports.txt')).write_text('Init\nInit\nBase\n')
                    (replay / (staged + '.objects.txt')).write_text(str(obj) + '\n')
                    stages = [{'stage': staged, 'source_modules': [ordinary], 'olean_sha256': sha(linked / (staged + '.olean'))}]
                else:
                    staged = ordinary
                    self.assertEqual(merge_objects(producer_sources, linked), 1)
                    self.assertTrue(obj.samefile(linked / obj.name))
                    stages = []
                write(replay / 'report.json', {'complete': True, 'staged_root': staged, 'chunks': stages})
                cond_folder = 'agent24-raw49-canonical35' if raw == 49 else folder
                membership = {49: 'Raw49Canonical37Membership', 46: RAW46_MEMBERSHIP}.get(raw)
                if membership:
                    member_folder = 'agent19-raw49-c80' if raw == 49 else folder
                    compile_src(repo / 'im-results' / member_folder / (membership + '.lean'),
                                membership, 'import Base\n')
                compile_src(repo / 'im-results' / cond_folder / (cond + '.lean'), cond,
                            'import ' + predecessor + '\n' +
                            ('import ' + membership + '\n' if membership else ''))
                compile_src(work / (bridge + '.lean'), bridge, 'import ' + staged + '\n')
                ns = 'BB6.' + AGENT_BY_RAW[raw] + final
                theorem = ns + '.exact_at_champion_score'
                final_src = work / (final + '.lean') if raw == 42 else repo / 'im-results' / folder / (final + '.lean')
                proof = 'True.intro' if raw == 42 else 'Classical.choice (show Nonempty True from ⟨True.intro⟩)'
                compile_src(final_src, final, f'import {cond}\nimport {bridge}\nnamespace {ns}\ntheorem exact_at_champion_score : True := {proof}\nend {ns}\n')
                receipt = {'previous_residual_count': before, 'remaining_residual_count': after,
                           'source_revision': rev, 'exact_at_champion_score': theorem, 'axioms': {theorem: [] if raw == 42 else ['Classical.choice']},
                           'root_sha256' if raw == 42 else 'root_olean_sha256': sha(linked / (final + '.olean')),
                           f'raw{raw}_parent': {'manifest_sha256': sha(producer / 'manifest.json')},
                           'transport': {'staged_root': staged}}
                if raw == 42:
                    receipt['canonical37_predecessor'] = {'manifest_sha256': base_pin}
                else:
                    receipt[PREDECESSOR_RECEIPT_KEY[raw]] = prev_receipt
                if raw == 46:
                    receipt['raw46_transport'] = receipt.pop('transport')
                    receipt['raw46_parent'].update(RAW46_CLAIM, run_id=47368274713, artifact_id=15859157581)
                    receipt['source_roots'] = {name + '.olean': sha(linked / (name + '.olean'))
                                               for name in (membership, cond, bridge, final)}
                path = work / 'evidence' / receipt_name
                write(path, receipt)
                prev_receipt = sha(path)
                out = root / f'delta{raw}'
                args = argparse.Namespace(raw=raw, repo=repo, linked=linked, work=work, output=out,
                                          delta=deltas, delta_pin=pins, base_pin=base_pin, parent_artifact=producer)
                with patch.dict(os.environ, {'GITHUB_SHA': rev, 'GITHUB_RUN_ID': '4242'}):
                    if raw == 46:
                        wrong = {**receipt, 'raw49_predecessor_sha256': '0'*64}
                        write(path, wrong)
                        with self.assertRaisesRegex(ValueError, 'wrong predecessor receipt'):
                            export(args)
                        wrong = {**receipt, 'axioms': {theorem: ['sorryAx']}}
                        write(path, wrong)
                        with self.assertRaisesRegex(ValueError, 'receipt axiom gate failed'):
                            export(args)
                        write(path, receipt)
                    export(args)
                # Every archived object must share the accepted inode; no duplicate disk copy.
                for archived in (out / "objects").rglob("*.olean"):
                    self.assertTrue(archived.samefile(linked / archived.relative_to(out / "objects")))
                if raw == 42:
                    # A later invocation can consume this exact accepted delta
                    # even if the original workflow failed *after* export.
                    pin = sha(out / 'delta.json')
                    endpoint = 'repos/FlareZ123/bb6/actions/runs/4242'
                    job, source_step, export_step = REMOTE_STEPS[42]
                    remote = {
                        endpoint: {'status': 'completed', 'conclusion': 'failure',
                                   'event': 'workflow_dispatch', 'path': REMOTE_WORKFLOW,
                                   'head_sha': rev},
                        endpoint + '/jobs?per_page=100': {'jobs': [
                            {'name': job, 'steps': [
                                {'name': source_step, 'conclusion': 'success'},
                                {'name': export_step, 'conclusion': 'success'}]}]},
                        endpoint + '/artifacts': {'artifacts': [
                            {'id': 42, 'name': 'canonical36-kernel-delta',
                             'expired': False, 'digest': 'sha256:' + 'a'*64}]},
                    }
                    authenticated = authenticate_remote_delta(out, pin, 4242, 42, remote.__getitem__)
                    self.assertEqual(authenticated['source_receipt_sha256'], prev_receipt)
                    self.assertEqual(authenticated['remaining_residual_count'], 36)
                    self.assertEqual(authenticated['delta_sha256'], pin)
                    with self.assertRaisesRegex(ValueError, 'remote delta pin mismatch'):
                        authenticate_remote_delta(out, '0'*64, 4242, 42, remote.__getitem__)
                    for key, update, message in (
                        (endpoint, {'status': 'in_progress'}, 'wrong completed successor producer'),
                        (endpoint, {'head_sha': '0'*40}, 'remote successor identity mismatch'),
                        (endpoint + '/jobs?per_page=100', {'jobs': [
                            {'name': job, 'steps': [
                                {'name': source_step, 'conclusion': 'failure'},
                                {'name': export_step, 'conclusion': 'success'}]}]},
                         'producer did not accept'),
                        (endpoint + '/artifacts', {'artifacts': [
                            {'name': 'canonical36-kernel-delta', 'expired': True}]},
                         'missing or ambiguous successor artifact'),
                    ):
                        bad = copy.deepcopy(remote)
                        bad[key].update(update)
                        with self.assertRaisesRegex(ValueError, message):
                            authenticate_remote_delta(out, pin, 4242, 42, bad.__getitem__)
                    resumed = root / 'resumed-canonical36'
                    chain36 = materialize(pristine, base_pin, [out], [pin], resumed)
                    self.assertEqual(chain36[0]['source_receipt_sha256'], prev_receipt)
                    self.assertTrue((resumed / (final + '.olean')).samefile(
                        out / 'objects' / (final + '.olean')))
                    shutil.rmtree(resumed)
                deltas.append(out)
                pins.append(sha(out / 'delta.json'))
                predecessor = final
            fresh = root / 'fresh'
            chain = materialize(pristine, base_pin, deltas, pins, fresh)
            self.assertEqual(chain[-1]['remaining_residual_count'], 33)
            self.assertTrue((fresh / (predecessor + '.olean')).is_file())
            self.assertTrue((fresh / "Base.olean").samefile(pristine / "Base.olean"))
            final_rel = predecessor + ".olean"
            self.assertTrue((fresh / final_rel).samefile(deltas[-1] / "objects" / final_rel))
            baseline = digest(deltas[-1] / "objects" / final_rel)
            shutil.rmtree(fresh)
            self.assertEqual(digest(deltas[-1] / "objects" / final_rel), baseline)
            with self.assertRaisesRegex(ValueError, 'delta pin mismatch'):
                materialize(linked, base_pin, deltas, pins[:-1] + ['0'*64], root / 'badpin')
            with self.assertRaisesRegex(ValueError, 'wrong predecessor manifest'):
                materialize(pristine, base_pin, list(reversed(deltas)), list(reversed(pins)), root / 'badorder')
            copy_base = root / 'changed-base'
            shutil.copytree(pristine, copy_base)
            (copy_base / 'Base.olean').write_bytes(b'bad')
            with self.assertRaisesRegex(ValueError, 'base object mismatch'):
                materialize(copy_base, base_pin, deltas, pins, root / 'badbase')
            # Break the archived delta; a fresh reimport must reject it.
            (deltas[-1] / 'sources' / (predecessor + '.lean')).write_text('bad')
            with self.assertRaisesRegex(ValueError, 'delta file inventory mismatch'):
                materialize(linked, base_pin, deltas, pins, root / 'tamper')


if __name__ == '__main__':
    unittest.main()
