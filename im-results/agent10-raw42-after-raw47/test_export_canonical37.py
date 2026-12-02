#!/usr/bin/env python3
"""Fixture tests for the replay-aware Canonical37 closure exporter."""

from __future__ import annotations

import argparse
import importlib.util
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

MODULE_PATH = Path(__file__).with_name("export_canonical37.py")
SPEC = importlib.util.spec_from_file_location("export_canonical37", MODULE_PATH)
assert SPEC and SPEC.loader
exporter = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(exporter)


class ExportCanonical37Tests(unittest.TestCase):
    def test_real_canonical41_source_generator_contract(self) -> None:
        # Keep the integration fixture below, but independently exercise the
        # actual checked-in producer modules, not stubs that echo our own
        # expectations. A fresh interpreter isolates the fixture's sys.modules.
        # This needs no Lean objects, external downloads or API credentials.
        with tempfile.TemporaryDirectory() as temporary:
            output = Path(temporary)
            script = (
                "import sys\n"
                "from pathlib import Path\n"
                "sys.path.insert(0, sys.argv[1])\n"
                "import export_canonical37 as exporter\n"
                "result = exporter.reconstruct_canonical41_extra(Path(sys.argv[2]))\n"
                "print(result.name)\n"
            )
            subprocess.run(
                [sys.executable, "-c", script, str(MODULE_PATH.parent), str(output)],
                cwd=exporter.REPO,
                check=True,
            )
            ready = output / "Canonical46Ready106R79R83R85R69R73R78.lean"
            extra = output / "Canonical41Extra63R61R67R59R122.lean"
            self.assertTrue(ready.is_file())
            self.assertTrue(extra.is_file())
            self.assertIn("namespace BB6.Agent2Canonical46Ready106R79R83R85R69R73R78",
                          ready.read_text())
            self.assertEqual(extra.read_text().splitlines()[0],
                             "import Canonical46Ready106R79R83R85R69R73R78")
            self.assertIn("namespace BB6.Agent31Canonical41Extra63R61R67R59R122",
                          extra.read_text())
            # Compare the real producer's files with the *next* consumer,
            # not just the exporter. A stale duplicated name previously
            # passed this test and blocked the export checkpoint.
            checkpoint_path = exporter.REPO / "tools" / "canonical37_export_checkpoint.py"
            checkpoint_spec = importlib.util.spec_from_file_location(
                "canonical37_export_checkpoint_contract", checkpoint_path)
            assert checkpoint_spec and checkpoint_spec.loader
            checkpoint = importlib.util.module_from_spec(checkpoint_spec)
            checkpoint_spec.loader.exec_module(checkpoint)
            required_pair = {
                name for name in checkpoint.REQUIRED_GENERATED
                if name.startswith(("Canonical46Ready", "Canonical41Extra"))
            }
            self.assertEqual(required_pair, {ready.stem, extra.stem})

    def test_manifest_helper_resolves_synthetic_replay_imports(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            generated = root / "generated"
            canonical = root / "canonical"
            work = root / "work"
            generated.mkdir()
            canonical.mkdir()
            work.mkdir()
            modules = {
                "Agent17Canonical37ClosureFixtureRoot": (
                    "import Agent17Canonical37ClosureFixtureBridge\n"
                    "theorem marker : True := True.intro\n"
                ),
                "Agent17Canonical37ClosureFixtureBridge": (
                    "import Agent17Canonical37ClosureFixtureRaw39Bridge\n"
                    "import Agent17Canonical37ClosureFixtureRaw47Stage\n"
                ),
                "Agent17Canonical37ClosureFixtureRaw39Bridge": (
                    "import Agent17Canonical37ClosureFixtureRaw39Stage\n"
                ),
            }
            for module, source in modules.items():
                (generated / f"{module}.lean").write_text(source)
                (canonical / f"{module}.olean").write_bytes((module + "-olean").encode())

            raw39_stage = "Agent17Canonical37ClosureFixtureRaw39Stage"
            raw47_stage = "Agent17Canonical37ClosureFixtureRaw47Stage"
            raw39_object = canonical / f"{raw39_stage}.olean"
            raw47_object = canonical / f"{raw47_stage}.olean"
            raw39_object.write_bytes(b"raw39-stage-object")
            raw47_object.write_bytes(b"raw47-stage-object")
            tool_hashes = {
                "KernelStage.lean": "1" * 64,
                "KernelStage.c": "2" * 64,
                "kernelstage": "3" * 64,
            }
            raw39_entry = {
                "kind": "raw39",
                "module": raw39_stage,
                "stage_olean_sha256": exporter.sha(raw39_object),
                "report_sha256": "4" * 64,
                "imports_sha256": "5" * 64,
                "objects_sha256": "6" * 64,
                "source_modules_sha256": "7" * 64,
                "tool_sha256": tool_hashes,
                "imports": [],
            }
            raw47_entry = {
                "kind": "raw47",
                "module": raw47_stage,
                "stage_olean_sha256": exporter.sha(raw47_object),
                "report_sha256": "8" * 64,
                "imports_sha256": "9" * 64,
                "objects_sha256": "a" * 64,
                "source_modules_sha256": "b" * 64,
                "tool_sha256": tool_hashes,
                "imports": [raw39_stage],
            }
            (generated / f"{raw39_stage}.lean").write_text(
                exporter.make_replay_descriptor(raw39_entry)
            )
            (generated / f"{raw47_stage}.lean").write_text(
                exporter.make_replay_descriptor(raw47_entry)
            )

            fake_prefix = root / "fake-lean-prefix"
            (fake_prefix / "bin").mkdir(parents=True)
            (fake_prefix / "bin" / "lean").write_text("fixture compiler binary")
            lean_stub = root / "lean"
            lean_stub.write_text(
                "#!/bin/sh\n"
                "case \"$1\" in\n"
                "  --version) echo 'Lean (version 4.36.0-rc2, fixture)' ;;\n"
                f"  --print-prefix) echo '{fake_prefix}' ;;\n"
                "  *) exit 0 ;;\n"
                "esac\n"
            )
            lean_stub.chmod(0o755)
            manifest_path = root / "manifest.json"
            root_source = generated / "Agent17Canonical37ClosureFixtureRoot.lean"
            helper = exporter.REPO / "tools/lean_compile_closure.py"
            subprocess.run(
                [
                    sys.executable,
                    str(helper),
                    str(root_source),
                    "--manifest-only",
                    "--artifact-dir",
                    str(canonical),
                    "--source-root",
                    str(generated),
                    "--manifest",
                    str(manifest_path),
                    "--workdir",
                    str(work),
                    "--lean",
                    str(lean_stub),
                ],
                check=True,
                capture_output=True,
                text=True,
            )
            manifest = json.loads(manifest_path.read_text())
            self.assertEqual(
                {entry["module"] for entry in manifest["modules"]},
                set(modules) | {raw39_stage, raw47_stage},
            )
            stage_map = {entry["module"]: entry for entry in manifest["modules"]}
            self.assertIn(raw39_stage, stage_map[raw47_stage]["project_imports"])


    def test_prepare_and_package_replay_aware_closure(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            repo = root / "repo"
            work = root / "work"
            generated = work / "canonical37-generated-sources"
            canonical = work / "canonical"
            evidence = work / "evidence"
            output = work / "closure"
            for directory in (repo, work, canonical, evidence):
                directory.mkdir(parents=True, exist_ok=True)

            # The real exporter regenerates Raw39LAComplete. Use a tiny fixture
            # generator here and pin its exact output to a fake accepted 0LA manifest.
            generator = repo / "im-results/agent11-raw39/prepare_raw39la_frontier.py"
            generator.parent.mkdir(parents=True, exist_ok=True)
            generator.write_text(
                "import argparse\n"
                "from pathlib import Path\n"
                "p = argparse.ArgumentParser()\n"
                "p.add_argument('--work', type=Path, required=True)\n"
                "p.add_argument('--out', type=Path, required=True)\n"
                "a = p.parse_args()\n"
                "a.work.mkdir(parents=True, exist_ok=True)\n"
                "a.out.mkdir(parents=True, exist_ok=True)\n"
                "(a.out / 'Raw39LAComplete.lean').write_text("
                "'theorem Raw39LAComplete : True := True.intro\\n')\n"
            )

            # Exercise the production detached-worktree path against a local
            # bare origin; the generator itself is deliberately tiny.
            remote = root / "repo-origin.git"
            subprocess.run(["git", "init", "--bare", str(remote)], check=True,
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            subprocess.run(["git", "init", str(repo)], check=True,
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            subprocess.run(["git", "-C", str(repo), "config", "user.name", "Fixture"], check=True)
            subprocess.run(["git", "-C", str(repo), "config", "user.email", "fixture@example.invalid"], check=True)
            subprocess.run(["git", "-C", str(repo), "remote", "add", "origin", str(remote)], check=True)
            subprocess.run(["git", "-C", str(repo), "add", str(generator.relative_to(repo))], check=True)
            subprocess.run(["git", "-C", str(repo), "commit", "-m", "fixture Raw39 generator"],
                           check=True, stdout=subprocess.DEVNULL)
            subprocess.run(["git", "-C", str(repo), "push", "origin", "HEAD"], check=True,
                           stdout=subprocess.DEVNULL)
            fixture_raw39_revision = subprocess.check_output(
                ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True
            ).strip()

            # The production workflow regenerates these five semantic child
            # sources before exporting Canonical37. Reproduce those outputs in
            # the isolated fixture repository (Raw39LAComplete above is the
            # separate accepted 0LA source pin).
            raw39_children = repo / "im-results" / "agent11-raw39"
            raw39_children.mkdir(parents=True, exist_ok=True)
            raw39_child_names = (
                "Raw39LBComplete", "Raw391LAComplete", "Raw391REComplete",
                "Raw390LEComplete", "Raw391LEComplete",
            )
            for module in raw39_child_names:
                (raw39_children / (module + ".lean")).write_text(
                    f"theorem {module} : True := True.intro\n"
                )

            # Stub the deterministic Canonical41 source generator used by the
            # production exporter, keeping this fixture independent of artifacts.
            ready_dir = repo / "im-results/agent2-ready-union"
            ready_dir.mkdir(parents=True, exist_ok=True)
            (ready_dir / "Canonical46SevenReadyAfterSharp.lean").write_text(
                "namespace BB6.Agent2Canonical46SevenReady\n"
                "noncomputable def roster46 := []\n"
                "theorem count46 : roster46.length = 46 := by omega\n"
                "abbrev readyParents : List PartialMachine :=\n"
                "  [p106, p79, p83, p85, p69, p73, p78]\n"
            )
            resume_ready_stub = [
                "from pathlib import Path",
                "",
                "def subset_source(raws, output):",
                "    assert raws == ['106', '79', '83', '85', '69', '73', '78']",
                "    source = Path(output) / 'Canonical46Ready106R79R83R85R69R73R78.lean'",
                "    source.write_text('namespace BB6.Agent2Canonical46Ready106R79R83R85R69R73R78\\n')",
                "    return source, 'BB6.Agent2Canonical46Ready106R79R83R85R69R73R78', []",
            ]
            (ready_dir / "resume_ready_union.py").write_text("\n".join(resume_ready_stub) + "\n")
            extra_ready_stub = [
                "from pathlib import Path",
                "",
                "def generate(raws, prior, prior_ns, output):",
                "    assert raws == ['63', '61', '67', '59', '122']",
                "    assert prior['remaining_residual_count'] == 46",
                "    assert prior['root'] == 'Canonical46Ready106R79R83R85R69R73R78.olean'",
                "    assert prior_ns == 'BB6.Agent2Canonical46Ready106R79R83R85R69R73R78'",
                "    source = Path(output) / 'Canonical41Extra63R61R67R59R122.lean'",
                "    source.write_text('import Canonical46Ready106R79R83R85R69R73R78\\n')",
                "    return source, 'BB6.Agent31Canonical41Extra63R61R67R59R122', []",
            ]
            (ready_dir / "extra_ready_union.py").write_text("\n".join(extra_ready_stub) + "\n")
            # Raw112Data arrives in the authenticated nested source archive.
            # FourHoleData is also present there in this fixture, but the
            # production exporter must independently include its deterministic
            # generated producer source when the optional Raw55 branch is off.
            raw112_archive = canonical / "raw112-source-archive"
            raw112_archive.mkdir(parents=True)
            (raw112_archive / "Raw112Data.lean").write_text(
                "theorem Raw112Data : True := True.intro\n"
            )
            (raw112_archive / "FourHoleData.lean").write_text(
                "theorem FourHoleData : True := True.intro\n"
            )
            tnf_source_root = repo / "im-results/agent31-three-hole-tnf"
            tnf_source_root.mkdir(parents=True, exist_ok=True)
            (tnf_source_root / "FourHoleData.lean").write_text(
                "theorem FourHoleData : True := True.intro\n"
            )

            # Tracked theorem root and real generated bridge sources.
            root_source = repo / exporter.ROOT_SOURCE
            root_source.parent.mkdir(parents=True, exist_ok=True)
            root_source.write_text("theorem exact_at_champion_score : True := True.intro\n")
            (work / "Raw39Canonical40Bridge.lean").write_text(
                "import Raw39LAComplete\nimport Canonical40Extra57\nimport A10Raw39SliceChunk0000\n"
            )
            raw47_bridge_source = (
                "import Raw39Canonical40Bridge\nimport A50Raw47SliceChunk0000\n"
            )

            raw39_la_source = (
                "theorem Raw39LAComplete : True := True.intro\n"
            )
            raw39_la_object = canonical / "Raw39LAComplete.olean"
            raw39_la_object.write_bytes(b"raw39-la-object")
            raw39_la_source_sha = exporter.hashlib.sha256(
                raw39_la_source.encode()
            ).hexdigest()
            raw39_la_object_sha = exporter.sha(raw39_la_object)
            raw39_parent = {
                "producers": {
                    "0LA": {
                        "run_id": "456",
                        "artifact_id": 12345,
                        "artifact_sha256": "c" * 64,
                        "source_revision": fixture_raw39_revision,
                    }
                }
            }
            raw39_source_manifest = {
                "artifact_name": "raw39-0LA-semantic-proof",
                "workflow": {"run_id": "456"},
                "proof_source_revision": fixture_raw39_revision,
                "modules": [{
                    "module": "Raw39LAComplete",
                    "source_sha256": raw39_la_source_sha,
                    "olean_sha256": raw39_la_object_sha,
                }],
            }
            raw39_object_merge = {
                "conflicts": [],
                "kernel_equivalent_duplicates": [],
            }
            (evidence / "raw39-parent-accepted.json").write_text(json.dumps(raw39_parent))
            (evidence / "raw39-la-source-manifest.json").write_text(json.dumps(raw39_source_manifest))
            (evidence / "raw39-object-merge.json").write_text(json.dumps(raw39_object_merge))

            # Canonical40Extra57 is generated from the accepted Raw57 parent.
            raw57_source_rel = "im-results/agent1-raw57/Raw57ParentCover.lean"
            raw57_source = repo / raw57_source_rel
            raw57_source.parent.mkdir(parents=True, exist_ok=True)
            raw57_source.write_text("theorem raw57_parent_cover : True := True.intro\n")
            raw57_object = canonical / "Raw57ParentCover.olean"
            raw57_object.write_bytes(b"raw57-parent-object")
            canonical40_source = canonical / "Canonical40Extra57.lean"
            canonical40_source.write_text(
                "import Raw57ParentCover\ntheorem canonical40_extra : True := True.intro\n"
            )
            # Raw57 generated data modules and retained Raw39 complete
            # modules live below nested artifact directories. Preserve them.
            nested_raw57 = canonical / "canonical40-raw57" / "sources"
            nested_raw57.mkdir(parents=True)
            raw57_modules = (
                "Raw57LA1Data", "Raw57LB0Data", "Raw57LB1Data", "Raw57LC0Data",
                "Raw57LC1Data", "Raw57LD0Data", "Raw57LE1Data", "Raw57LF0Data",
                "Raw57LF1Data", "Raw57RAData", "Raw57RA1Data", "Raw57RB0Data",
                "Raw57RB1Data", "Raw57RC0Data", "Raw57RC1Data", "Raw57RE0Data",
                "Raw57RE1Data", "Raw57RF0Data", "Raw57RF1Data",
            )
            for module in raw57_modules:
                (nested_raw57 / (module + ".lean")).write_text(
                    f"theorem {module} : True := True.intro\n"
                )
            nested_raw39 = canonical / "raw39-source" / "complete"
            nested_raw39.mkdir(parents=True)
            (nested_raw39 / "Raw391REComplete.lean").write_text(
                "theorem Raw391REComplete : True := True.intro\n"
            )
            canonical40_object = canonical / "Canonical40Extra57.olean"
            canonical40_object.write_bytes(b"canonical40-extra-object")
            raw57_parent_spec = {
                "run_id": "789",
                "artifact_id": 23456,
                "artifact_sha256": "d" * 64,
                "revision": "fixture-revision",
                "label": "Raw57 parent",
                "theorem": "BB6.Agent29Raw57.literal_cover",
            }
            canonical40_delta = {
                "source_revision": "fixture-revision",
                "parent": raw57_parent_spec,
                "root_sha256": exporter.sha(canonical40_object),
                "delta_objects": {
                    "Raw57ParentCover.olean": exporter.sha(raw57_object),
                },
            }
            (evidence / "canonical40-raw57-delta.json").write_text(json.dumps(canonical40_delta))
            canonical40_source_pin = {
                "module": "Canonical40Extra57",
                "source_path": "Canonical40Extra57.lean",
                "source_sha256": exporter.sha(canonical40_source),
                "accepted_olean_sha256": exporter.sha(canonical40_object),
                "recompiled_olean_sha256": exporter.sha(canonical40_object),
                "canonical40_delta_run_id": 46075158700,
                "canonical40_delta_artifact_id": 15234886499,
                "canonical40_delta_artifact_sha256": "e" * 64,
                "canonical40_delta_source_revision": "fixture-revision",
                "canonical40_delta_report_sha256": exporter.sha(evidence / "canonical40-raw57-delta.json"),
                "raw57_parent": raw57_parent_spec,
                "raw57_parent_source_path": raw57_source_rel,
                "raw57_parent_source_sha256": exporter.sha(raw57_source),
                "raw57_parent_object_sha256": exporter.sha(raw57_object),
            }

            # Native KernelStage chunk modules have no source .lean files.
            # Their imports/object metadata and tool files provide provenance.
            raw39_meta = work / "raw39-replay-metadata"
            raw47_meta = work / "raw47-kernel-replay"
            raw39_meta.mkdir()
            raw47_meta.mkdir()
            (raw47_meta / "Raw47KernelBridge.lean").write_text(raw47_bridge_source)
            raw39_stage = "A10Raw39SliceChunk0000"
            raw47_stage = "A50Raw47SliceChunk0000"
            (raw39_meta / f"{raw39_stage}.imports.txt").write_text("")
            (raw39_meta / f"{raw39_stage}.objects.txt").write_text("Raw39Input.olean\n")
            (raw47_meta / f"{raw47_stage}.imports.txt").write_text(raw39_stage + "\n")
            (raw47_meta / f"{raw47_stage}.objects.txt").write_text("Raw47Input.olean\n")

            tool_hashes = {}
            for tool_dir in (work / "kernel-tool", work / "raw47-stage-tool"):
                tool_dir.mkdir()
                for filename, content_value in {
                    "KernelStage.lean": "def kernelStage := True\n",
                    "KernelStage.c": "int kernel_stage(void) { return 1; }\n",
                    "kernelstage": "kernel-stage-fixture-binary",
                }.items():
                    (tool_dir / filename).write_text(content_value)

            stage_objects = {
                raw39_stage: canonical / f"{raw39_stage}.olean",
                raw47_stage: canonical / f"{raw47_stage}.olean",
            }
            for path in stage_objects.values():
                path.write_bytes((path.stem + "-fixture-object").encode())

            raw39_report = {
                "mode": "chunked-kernel-replay",
                "chunks": [{
                    "stage": raw39_stage,
                    "source_modules": ["Raw39SourceModule"],
                    "olean_sha256": exporter.sha(stage_objects[raw39_stage]),
                }],
            }
            raw47_report = {
                "mode": "chunked-kernel-replay",
                "chunks": [{
                    "stage": raw47_stage,
                    "source_modules": ["Raw47SourceModule"],
                    "olean_sha256": exporter.sha(stage_objects[raw47_stage]),
                }],
            }
            (evidence / "raw39-replay-report.json").write_text(json.dumps(raw39_report))
            (evidence / "raw47-kernel-replay-report.json").write_text(json.dumps(raw47_report))

            raw112 = {
                "source_revision": "fixture-revision",
                "raw112_parent_theorem": "BB6.Agent47Raw112.parent_cover",
                "remaining_residual_count": 38,
                "raw39_transport_mode": "chunked-kernel-replay",
                "raw39_bridge_source_sha256": exporter.sha(work / "Raw39Canonical40Bridge.lean"),
                "roots": {
                    "Raw39Canonical40Bridge.olean": exporter.hashlib.sha256(
                        b"raw39-bridge-object"
                    ).hexdigest(),
                },
                "exact_at_champion_score": "BB6.Agent10Raw112Canonical38AfterRaw39.exact_at_champion_score",
                "accepted_predecessor": {
                    "canonical40": {
                        "run_id": 46075158700,
                        "artifact_id": 15234886499,
                        "artifact_sha256": "e" * 64,
                    },
                    "canonical40_source_pin": canonical40_source_pin,
                },
            }
            conditional = {
                "source_revision": "fixture-revision",
                "predecessor_source_revision": "fixture-revision",
                "raw47_parent_table": exporter.RAW47_TABLE,
                "raw47_cover_hypothesis": "Cover (WeightedBound 6766859) p47",
                "predecessor_remaining_residual_count": 38,
                "remaining_residual_count_conditional_on_raw47_cover": 37,
                "theorems": {},
            }
            (evidence / exporter.EVIDENCE_FILES[0]).write_text(json.dumps(raw112))
            (evidence / exporter.EVIDENCE_FILES[1]).write_text(json.dumps(conditional))

            original_repo = exporter.REPO
            try:
                exporter.REPO = repo
                # Prepare writes the replay stage index, regenerates and checks
                # Raw39LAComplete, copies replay metadata, and emits descriptors.
                self.assertEqual(exporter.prepare(argparse.Namespace(work=work, output=generated)), 0)
                self.assertEqual(
                    (generated / "Raw57LB1Data.lean").read_text(),
                    "theorem Raw57LB1Data : True := True.intro\n",
                )
                self.assertEqual(
                    (generated / "Raw391REComplete.lean").read_text(),
                    "theorem Raw391REComplete : True := True.intro\n",
                )
                for module in raw39_child_names + ("Raw112Data", "FourHoleData"):
                    self.assertEqual(
                        (generated / (module + ".lean")).read_text(),
                        f"theorem {module} : True := True.intro\n",
                    )
                stage_index = json.loads((evidence / "replay-stage-index.json").read_text())
                self.assertEqual(
                    {entry["module"] for entry in stage_index["stage_modules"]},
                    {raw39_stage, raw47_stage},
                )
                self.assertIn("import " + raw39_stage, (generated / f"{raw47_stage}.lean").read_text())

                # Build the Canonical37 linked environment and final proof evidence.
                for module, content_value in {
                    exporter.ROOT_MODULE: b"root-object",
                    "Raw39Canonical40Bridge": b"raw39-bridge-object",
                    "Raw47KernelBridge": b"raw47-bridge-object",
                }.items():
                    (canonical / f"{module}.olean").write_bytes(content_value)
                required_theorems = {
                    exporter.ROOT_THEOREM,
                    "BB6.Agent29Raw47AfterRaw112.literal_eq_accepted_parent",
                    "BB6.Agent29Raw47AfterRaw112.p47_source_cover",
                    "BB6.Agent29Raw47AfterRaw112.sound_integrated",
                    "BB6.Agent29Raw47AfterRaw112.count37",
                }
                raw47 = {
                    "source_revision": "fixture-revision",
                    "previous_residual_count": 38,
                    "remaining_residual_count": 37,
                    "raw47_accepted_run_id": exporter.RAW47_RUN_ID,
                    "raw47_accepted_parent": {"table": exporter.RAW47_TABLE},
                    "exact_at_champion_score": exporter.ROOT_THEOREM,
                    "root_olean_sha256": exporter.sha(canonical / f"{exporter.ROOT_MODULE}.olean"),
                    "source_sha256": exporter.sha(root_source),
                    "raw47_transport": {"relocation": {"report": raw47_report}},
                    "theorems": {name: ["propext"] for name in required_theorems},
                }
                (evidence / exporter.EVIDENCE_FILES[2]).write_text(json.dumps(raw47))

                # Add the bridge, generated Raw39 source, and synthetic stage sources.
                source_paths = {
                    "Raw39LAComplete": generated / "Raw39LAComplete.lean",
                    "Canonical40Extra57": generated / "Canonical40Extra57.lean",
                    "Raw57ParentCover": raw57_source,
                    "Raw39Canonical40Bridge": generated / "Raw39Canonical40Bridge.lean",
                    "Raw47KernelBridge": generated / "Raw47KernelBridge.lean",
                    raw39_stage: generated / f"{raw39_stage}.lean",
                    raw47_stage: generated / f"{raw47_stage}.lean",
                }
                imports = {
                    exporter.ROOT_MODULE: ["Raw47KernelBridge"],
                    "Raw47KernelBridge": ["Raw39Canonical40Bridge", raw47_stage],
                    "Raw39Canonical40Bridge": ["Raw39LAComplete", "Canonical40Extra57", raw39_stage],
                    "Raw39LAComplete": [],
                    "Canonical40Extra57": ["Raw57ParentCover"],
                    "Raw57ParentCover": [],
                    raw39_stage: [],
                    raw47_stage: [raw39_stage],
                }
                modules = []
                for module, source_path in source_paths.items():
                    object_path = canonical / f"{module}.olean"
                    if not object_path.exists():
                        object_path.write_bytes((module + "-fixture-object").encode())
                    modules.append({
                        "module": module,
                        "olean_path": f"{module}.olean",
                        "source_path": (
                            raw57_source_rel if module == "Raw57ParentCover" else str(source_path)
                        ),
                        "source_kind": "tracked" if module == "Raw57ParentCover" else "external",
                        "source_sha256": exporter.sha(source_path),
                        "olean_sha256": exporter.sha(object_path),
                        "project_imports": imports[module],
                    })
                modules.append({
                    "module": exporter.ROOT_MODULE,
                    "olean_path": f"{exporter.ROOT_MODULE}.olean",
                    "source_path": exporter.ROOT_SOURCE,
                    "source_kind": "tracked",
                    "source_sha256": exporter.sha(root_source),
                    "olean_sha256": exporter.sha(canonical / f"{exporter.ROOT_MODULE}.olean"),
                    "project_imports": imports[exporter.ROOT_MODULE],
                })
                manifest = {
                    "schema_version": 1,
                    "artifact_name": "canonical37-kernel-closure",
                    "claim": {
                        "theorem": exporter.ROOT_THEOREM,
                        "parent_table": exporter.RAW47_TABLE,
                        "weighted_bound": 6766859,
                    },
                    "lean_version": "Lean (version 4.36.0-rc2, fixture)",
                    "workflow": {"run_id": "123", "workflow_head_sha": "fixture-revision"},
                    "proof_source_revision": "fixture-revision",
                    "module_count": len(modules),
                    "roots": [{"module": exporter.ROOT_MODULE}],
                    "modules": modules,
                    "provenance_inputs": [
                        {"path": str(evidence / name), "sha256": exporter.sha(evidence / name)}
                        for name in exporter.EVIDENCE_FILES
                    ],
                }
                manifest_path = output / "manifest.json"
                output.mkdir(parents=True, exist_ok=True)
                manifest_path.write_text(json.dumps(manifest))

                result = exporter.package(argparse.Namespace(
                    canonical_dir=canonical,
                    manifest=manifest_path,
                    evidence_dir=evidence,
                    checkpoint_report=evidence / "raw47-kernel-replay-report.json",
                    output_dir=output,
                ))
            finally:
                exporter.REPO = original_repo

            self.assertEqual(result, 0)
            packaged = json.loads(manifest_path.read_text())
            packaged_map = {entry["module"]: entry for entry in packaged["modules"]}
            for stage in (raw39_stage, raw47_stage):
                entry = packaged_map[stage]
                self.assertEqual(entry["source_kind"], "kernel-replay-generated")
                descriptor = output / entry["source_path"]
                self.assertEqual(exporter.sha(descriptor), entry["source_sha256"])
            receipt = json.loads((output / "closure_receipt.json").read_text())
            self.assertEqual(receipt["kernel_replay_module_count"], 2)
            self.assertEqual(receipt["raw39_replay_chunk_count"], 1)
            self.assertEqual(receipt["checkpoint_chunk_count"], 1)
            self.assertEqual(receipt["raw39_la_source_pin"]["object_merge_mode"], "identical-object")
            self.assertEqual(receipt["canonical40_source_pin"], canonical40_source_pin)
            self.assertEqual(set(receipt["evidence_sha256"]), set(exporter.EVIDENCE_FILES))
            self.assertTrue((output / "evidence/replay-tools/raw39/KernelStage.lean").is_file())
            self.assertTrue((output / "evidence/replay-metadata/raw47/A50Raw47SliceChunk0000.imports.txt").is_file())


if __name__ == "__main__":
    unittest.main()
