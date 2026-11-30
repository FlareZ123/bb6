#!/usr/bin/env python3
"""Resolve the authenticated Raw112 import root without guessing among copies."""
from __future__ import annotations

import hashlib
from pathlib import Path

MODULE = "Raw112Canonical38AfterRaw39.olean"
COVER = "Raw112ClosedCover.olean"
PARENT_THEOREM = "BB6.Agent47Raw112.parent_cover"


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def merge_revalidated_profiles(
    original: dict, recompiled: dict, targets: list[str], ancestors: list[str],
    allowed: set[str],
) -> dict:
    """Refresh only this module's profiles in a cumulative accepted receipt.

    The Raw112 producer also records the earlier Raw39 bridge and successor
    profiles. Those authenticated ancestor entries are not outputs of the
    Raw112-only recompile. Keep them intact, while requiring exact key sets
    for both the original producer and this revalidation.
    """
    target_set, ancestor_set = set(targets), set(ancestors)
    _require(len(target_set) == len(targets) and
             len(ancestor_set) == len(ancestors) and
             not target_set.intersection(ancestor_set),
             "invalid overlapping or duplicate profile contract")
    expected = target_set | ancestor_set
    for label, profiles, names in (
        ("original cumulative receipt", original, expected),
        ("recompiled module", recompiled, target_set),
    ):
        _require(isinstance(profiles, dict), f"{label}: expected a profile map")
        actual = set(profiles)
        _require(actual == names,
                 f"{label}: missing {sorted(names - actual)}, unexpected {sorted(actual - names)}")
        for theorem, axioms in profiles.items():
            _require(isinstance(axioms, list) and all(isinstance(a, str) for a in axioms)
                     and set(axioms) <= allowed,
                     f"{label}: invalid or forbidden axioms for {theorem}: {axioms!r}")
    for theorem in targets:
        _require(set(recompiled[theorem]) == set(original[theorem]),
                 f"recompiled axiom profile differs from accepted receipt: {theorem}")
    return {**original, **recompiled}


def _inventory_map(manifest: dict) -> dict[str, dict]:
    rows = manifest.get("files")
    _require(isinstance(rows, list), "checkpoint manifest has no file inventory")
    inventory = {}
    for row in rows:
        path = row.get("path")
        _require(isinstance(path, str) and path not in inventory,
                 f"invalid or duplicate checkpoint inventory path: {path!r}")
        inventory[path] = row
    return inventory


def _verify_inventory_file(path: Path, work: Path, inventory: dict[str, dict]) -> None:
    relative = path.relative_to(work).as_posix()
    row = inventory.get(relative)
    _require(row is not None, f"checkpoint inventory omits {relative}")
    _require(row.get("size") == path.stat().st_size and
             row.get("sha256") == sha256_file(path),
             f"checkpoint inventory mismatch for {relative}")


def resolve_raw112_import_root(
    work: Path, receipt: dict, manifest: dict | None = None
) -> tuple[Path, list[Path]]:
    """Return the original canonical import directory and all authenticated root copies.

    The accepted parent lives directly in canonical/parts/<artifact>/<part>/.
    The only permitted second copy is the Raw47 sweep-extension linked overlay.
    Every copy must agree with the source receipt; when a checkpoint manifest is
    supplied, each copy and the Raw112 parent Cover object must also match its
    authenticated file inventory.
    """
    work = Path(work).resolve()
    _require(receipt.get("raw112_parent_theorem") == PARENT_THEOREM,
             "Raw112 parent theorem identity differs from the accepted receipt")
    _require(receipt.get("remaining_residual_count") == 38,
             "Raw112 predecessor residual count is not 38")
    expected = (receipt.get("roots") or {}).get(MODULE)
    _require(isinstance(expected, str) and len(expected) == 64 and
             all(char in "0123456789abcdef" for char in expected),
             "Raw112 receipt does not pin the expected root object hash")

    parts_root = work / "canonical" / "parts"
    _require(parts_root.is_dir(), f"missing canonical artifact parts directory: {parts_root}")
    candidates = sorted(path for path in work.rglob(MODULE) if path.is_file())
    _require(bool(candidates), f"no {MODULE} object exists in the restored checkpoint")

    direct: list[Path] = []
    overlays: list[Path] = []
    for path in candidates:
        _require(not path.is_symlink(), f"Raw112 root object must not be a symlink: {path}")
        try:
            relative = path.relative_to(parts_root)
        except ValueError as exc:
            raise ValueError(f"Raw112 root object is outside canonical artifact parts: {path}") from exc
        if len(relative.parts) == 3:
            direct.append(path)
        elif (len(relative.parts) == 5 and
              relative.parts[2:4] == ("raw47-sweep-extension", "linked")):
            overlays.append(path)
        else:
            raise ValueError(f"unexpected Raw112 root object location: {path}")

    _require(len(direct) == 1,
             f"expected one original canonical Raw112 import root, found {[str(p) for p in direct]}")
    selected = direct[0]
    selected_relative = selected.relative_to(parts_root)
    for overlay in overlays:
        overlay_relative = overlay.relative_to(parts_root)
        _require(overlay_relative.parts[:2] == selected_relative.parts[:2],
                 f"Raw47 overlay belongs to a different parent artifact: {overlay}")
    for path in candidates:
        observed = sha256_file(path)
        _require(observed == expected,
                 f"Raw112 root copy differs from its source receipt: {path} "
                 f"(expected {expected}, observed {observed})")

    cover = selected.parent / COVER
    _require(cover.is_file() and not cover.is_symlink(),
             f"accepted Raw112 parent Cover object is missing: {cover}")

    if manifest is not None:
        _require(receipt.get("source_revision") == manifest.get("proof_source_revision"),
                 "Raw112 source receipt revision differs from the authenticated checkpoint")
        inventory = _inventory_map(manifest)
        for path in candidates:
            _verify_inventory_file(path, work, inventory)
        _verify_inventory_file(cover, work, inventory)

    revalidation = receipt.get("revalidation")
    if revalidation is not None:
        _require(revalidation.get("revalidated_source_revision") == receipt.get("source_revision"),
                 "Raw112 revalidation source revision differs from the current receipt")
        _require(revalidation.get("root_olean_sha256") == expected,
                 "Raw112 revalidation root hash differs from the current receipt")
        _require(revalidation.get("theorem_source_sha256") == receipt.get("source_sha256"),
                 "Raw112 revalidation source hash differs from the current receipt")
        _require(revalidation.get("raw112_parent_cover_olean_sha256") == sha256_file(cover),
                 "Raw112 parent Cover object differs from the revalidation receipt")
        recorded = sorted(revalidation.get("duplicate_object_paths", []))
        actual = sorted(path.relative_to(work).as_posix() for path in candidates)
        _require(recorded == actual,
                 "Raw112 duplicate object paths differ from the revalidation receipt")

    return selected.parent, candidates
