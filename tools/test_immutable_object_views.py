"""Storage tests for the actual immutable object installation primitives."""
import errno
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from immutable_object_views import hardlink_object, merge_objects, digest, allocated_inventory


class ImmutableViewsTest(unittest.TestCase):
    def test_merge_and_remove_view(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src, dst = root / "src", root / "dst"
            src.mkdir()
            dst.mkdir()
            (src / "A.olean").write_bytes(b"checked A")
            self.assertEqual(merge_objects(src, dst), 1)
            a, b = src / "A.olean", dst / "A.olean"
            self.assertTrue(a.samefile(b))
            self.assertEqual(digest(a), digest(b))
            self.assertEqual(merge_objects(src, dst), 1)
            self.assertEqual(sum(d["files"] for d in allocated_inventory(src, dst).values()), 1)
            b.unlink()
            self.assertEqual(a.read_bytes(), b"checked A")
            b.write_bytes(b"wrong")
            with self.assertRaisesRegex(ValueError, "hash collision"):
                merge_objects(src, dst)
            self.assertEqual(b.read_bytes(), b"wrong")
            self.assertEqual(a.read_bytes(), b"checked A")

    def test_link_failure_no_copy(self):
        with tempfile.TemporaryDirectory() as tmp:
            src, dst = Path(tmp) / "A.olean", Path(tmp) / "B.olean"
            src.write_bytes(b"proof")
            with patch("immutable_object_views.os.link", side_effect=OSError(errno.EXDEV, "cross-device")):
                with self.assertRaises(OSError):
                    hardlink_object(src, dst)
            self.assertFalse(dst.exists())
            dst.symlink_to(src)
            with self.assertRaises(ValueError):
                hardlink_object(src, dst, allow_identical=True)
            self.assertTrue(dst.is_symlink())
            self.assertEqual(src.read_bytes(), b"proof")


if __name__ == "__main__":
    unittest.main()
