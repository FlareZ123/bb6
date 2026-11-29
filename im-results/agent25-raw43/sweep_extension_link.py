#!/usr/bin/env python3
"""Exact, read-only SweepData extension overlay for authenticated proof closures.

The caller must authenticate every input source/object against the two accepted
producer manifests first. This helper checks the sole real collision's exact
kernel inclusion, all other shared objects' exact kernel data, and global
added-name disjointness. It does not overwrite either accepted closure.
The caller must source-check the intended bridge and final theorem in the new
overlay, audit axioms, and preserve the upgrade receipt when exporting it.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
COMPARATOR = HERE.parent / 'agent11-raw39' / 'CompareKernelImportsBatch.lean'
EXTENSION = HERE / 'CheckKernelConservativeExtension.lean'
OLD = '44d38be4c8eb842f03159932301c6c7b0c990d936a5673ba8c5874a31244e655'
NEW = '31d80edeb0bb7cec3eae0324349dc25da29adfaa9e32f8576223912dd45976e9'
MODULE = 'SweepData.olean'
LEAN_SHA256 = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def index(files):
    result = {}
    for p in map(Path, files):
        p = p.resolve()
        assert p.is_file() and p.suffix == '.olean', p
        if p.name in result:
            assert sha(result[p.name]) == sha(p), p
        else:
            result[p.name] = p
    return result


def lines(path, items):
    values = [str(x) for x in items]
    assert all('\n' not in v and '\r' not in v for v in values)
    path.write_text(''.join(v + '\n' for v in values))


def link(src, dst):
    try:
        os.link(src, dst)
    except OSError:
        shutil.copy2(src, dst)


def build_sweep_extension_overlay(*, base, producer_files, work,
                                  comparator=COMPARATOR, extension=EXTENSION):
    """Return (overlay, receipt); do not mutate authenticated source closures.

    The overlay's hardlinked existing .oleans are read-only inputs. New source
    gates must write only new module names, never recompile a hardlinked input
    in place. If any check fails, fall back to the existing kernel replay.
    """
    base, work = Path(base).resolve(), Path(work).resolve()
    work.mkdir(parents=True, exist_ok=False)
    old = index(base.glob('*.olean'))
    new = index(producer_files)
    assert MODULE in old and MODULE in new
    assert sha(old[MODULE]) == OLD and sha(new[MODULE]) == NEW, \
        'not the exact accepted 10-to-13 SweepData collision'
    different = []
    for name in sorted(old.keys() & new.keys()):
        if name == MODULE:
            continue
        a, b = old[name], new[name]
        x, y = sha(a), sha(b)
        if x != y:
            different.append((name, a, b, x, y))
    pairs = work / 'exact-kernel-pairs.tsv'
    lines(pairs, [str(a) + '\t' + str(b) for _, a, b, _, _ in different])
    cmp = subprocess.run(['lean', '--run', str(comparator), str(pairs)],
                         text=True, capture_output=True, check=True)
    (work / 'exact-kernel-comparison.log').write_text(cmp.stdout + cmp.stderr)
    assert cmp.stdout.splitlines() == ['E'] * len(different), \
        'another shared module has different kernel data'
    # Check both complete project closures and all parts of the exact
    # standard-library installation. Module-system .olean.private and
    # .olean.server data must be read with their preceding parts.
    project = {p for m in (old, new) for name, p in m.items() if name != MODULE}
    sysroot = Path(subprocess.check_output(
        ['lean', '--print-prefix'], text=True).strip()).resolve()
    assert sha(sysroot / 'bin' / 'lean') == LEAN_SHA256, 'unexpected Lean binary'
    stdlib = {p.resolve() for p in (sysroot / 'lib' / 'lean').rglob('*.olean')}
    assert stdlib and not (project & stdlib)
    other = sorted(project | stdlib)
    parts = sorted({p for obj in other for p in (
        obj, obj.with_name(obj.name + '.server'),
        obj.with_name(obj.name + '.private')) if p.is_file()})
    others = work / 'other-objects.txt'
    lines(others, other)
    inventory = work / 'other-object-sha256.tsv'
    lines(inventory, [sha(p) + '\t' + str(p) for p in parts])
    result = subprocess.run([
        'lean', '--run', str(extension), str(old[MODULE]), str(new[MODULE]),
        str(others)], text=True, capture_output=True, check=True)
    (work / 'extension-check.log').write_text(result.stdout + result.stderr)
    match = re.fullmatch(
        r'PASS: preserved 174 old kernel declarations, 52 new kernel declarations, '
        r'checked added-name disjointness in (\d+) other objects \((\d+) module-data parts\)',
        result.stdout.strip())
    assert match and tuple(map(int, match.groups())) == (len(other), len(parts)), \
        'incomplete conservative-extension name scan'
    overlay = work / 'linked'
    overlay.mkdir()
    chosen = {**new, **old, MODULE: new[MODULE]}
    for name, p in chosen.items():
        link(p, overlay / name)
    # Retain original hashes and inputs in a separate receipt, rather than
    # claiming that the original accepted predecessor's object was unchanged.
    receipt = {
        'mode': 'authenticated-sweepdata-conservative-extension',
        'old_sha256': OLD, 'new_sha256': NEW,
        'old_object': str(old[MODULE]), 'new_object': str(new[MODULE]),
        'old_kernel_declarations_preserved': 174,
        'new_kernel_declarations': 52,
        'other_objects_checked': len(other),
        'project_objects_checked': len(project),
        'stdlib_objects_checked': len(stdlib),
        'module_data_parts_checked': len(parts),
        'lean_binary_sha256': LEAN_SHA256,
        'other_object_list_sha256': sha(others),
        'other_object_inventory_sha256': sha(inventory),
        'old_source_sha256': '3ab27c2a7b66a8a1758b532a78472e0bc35d941b14fbba0215a87a701eb95c9d',
        'new_source_sha256': '41fdbddc578b4861c402f4632634ab9f94938a7650cad7ae40709a71632b5512',
        'exact_kernel_equal_collisions': [
            {'module': n, 'base': x, 'producer': y, 'kernel_equal': True}
            for n, _, _, x, y in different],
        'extension_checker_sha256': sha(Path(extension)),
        'exact_comparator_sha256': sha(Path(comparator)),
        'base_module_count': len(old), 'producer_module_count': len(new),
        'overlay_module_count': len(chosen),
        'requires_final_source_gate': True,
    }
    (work / 'extension-receipt.json').write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    return overlay, receipt
