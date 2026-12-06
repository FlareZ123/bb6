"""Replay checkpoint packaging and pin authentication, with synthetic bytes."""
from pathlib import Path
import tempfile
import unittest

from raw42_replay_checkpoint import snapshot, authenticate, verify_files, restore_stage_metadata, write, PREFIX, ROOT, WORKFLOW, NAME
from immutable_object_views import digest


class Raw42Checkpoint(unittest.TestCase):
    def test_exact_prefix_and_pins(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            work = root / "work"
            source = work / "raw42-kernel-replay"
            (source / "objects").mkdir(parents=True)
            (work / "evidence").mkdir()
            pins = {"canonical37": "base-pin", "raw42": "parent-pin", "chunk_size": 64}
            write(work / "evidence" / "raw42-transport-inputs.json", pins)
            for name in ("relocation.txt", "roots.txt", "affected-objects.txt", "module-index.jsonl"):
                (source / name).write_text("exact plan\n")
            chunks = []
            for i in range(2):
                stage = PREFIX + f"Chunk{i:04d}"
                obj = source / "objects" / (stage + ".olean")
                obj.write_bytes(f"checked stage {i}".encode())
                for suffix in (".imports.txt", ".objects.txt"):
                    (source / (stage + suffix)).write_text("exact plan\n")
                chunks.append({"stage": stage, "olean_sha256": digest(obj)})
            write(source / "report.json", {"prefix": PREFIX, "root_module": ROOT,
                                           "staged_root": chunks[-1]["stage"], "chunks": chunks})
            (source / "objects" / (PREFIX + "Chunk0002.olean")).write_bytes(b"unfinished")
            out = root / "archive"
            pin = snapshot(work, out, 123, "abcd")
            manifest = verify_files(out, pin, pins)
            self.assertEqual(manifest["chunk_count"], 2)
            for chunk in chunks:
                rel = "objects/" + chunk["stage"] + ".olean"
                self.assertTrue((out / rel).samefile(source / rel))
            self.assertFalse((out / "objects" / (PREFIX + "Chunk0002.olean")).exists())
            # Simulate the resume path: checked objects and reconstructed report
            # exist, but chunk-level descriptor files have not been copied.
            for chunk in chunks:
                for suffix in (".imports.txt", ".objects.txt"):
                    (source / (chunk["stage"] + suffix)).unlink()
            self.assertEqual(restore_stage_metadata(out, source, pin), 2)
            for chunk in chunks:
                for suffix in (".imports.txt", ".objects.txt"):
                    name = chunk["stage"] + suffix
                    self.assertEqual(digest(source / name), manifest["files"][name])
            # Both export and another snapshot now see the saved metadata.
            again = root / "archive-again"
            pin2 = snapshot(work, again, 124, "efgh")
            self.assertEqual(verify_files(again, pin2, pins)["chunk_count"], 2)
            (source / (PREFIX + "Chunk0000.imports.txt")).write_text("wrong")
            with self.assertRaisesRegex(ValueError, "metadata collision"):
                restore_stage_metadata(out, source, pin)
            def api(path):
                if path.endswith("/artifacts"):
                    return {"artifacts": [{"name": NAME, "expired": False, "id": 789, "digest": "artifact"}]}
                return {"status": "completed", "event": "workflow_dispatch",
                        "path": WORKFLOW, "head_sha": "abcd"}
            self.assertEqual(authenticate(out, 123, pin, pins, api)["artifact_id"], 789)
            with self.assertRaisesRegex(ValueError, "producer run"):
                authenticate(out, 124, pin, pins, api)
            with self.assertRaisesRegex(ValueError, "manifest pin"):
                verify_files(out, "0" * 64, pins)
            with self.assertRaisesRegex(ValueError, "pins mismatch"):
                verify_files(out, pin, {**pins, "chunk_size": 32})
            (out / "relocation.txt").write_text("tampered")
            with self.assertRaisesRegex(ValueError, "file hash mismatch"):
                verify_files(out, pin, pins)

    def test_no_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.assertIsNone(snapshot(root, root / "archive", 123, "abcd"))
            self.assertFalse((root / "archive").exists())


if __name__ == "__main__":
    unittest.main()
