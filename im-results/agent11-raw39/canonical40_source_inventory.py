#!/usr/bin/env python3
"""Locate the unique authenticated Canonical40 delta report in an extracted artifact."""
from __future__ import annotations

from pathlib import Path


def find_canonical40_delta(work: Path, artifact_id: int) -> Path:
    """Find exactly one delta.json regardless of the artifact's internal ZIP layout."""
    metadata = Path(work) / "canonical40-raw57" / "metadata" / str(artifact_id)
    if not metadata.is_dir():
        raise FileNotFoundError(f"missing Canonical40 artifact metadata directory: {metadata}")
    matches = sorted(path for path in metadata.rglob("delta.json") if path.is_file())
    if len(matches) != 1:
        rendered = ", ".join(str(path) for path in matches) or "<none>"
        raise RuntimeError(
            f"expected exactly one Canonical40 delta.json under {metadata}; "
            f"found {len(matches)}: {rendered}"
        )
    return matches[0]
