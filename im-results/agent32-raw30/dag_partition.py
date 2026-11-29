"""Deterministic import-closed partition of a generated Lean proof DAG."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path


def partition(proof: Path, count: int, target: int) -> dict:
    if count < 1 or target < 1:
        raise ValueError('count and target must be positive')
    manifest_bytes = (proof / 'modules.json').read_bytes()
    manifest = json.loads(manifest_bytes)
    modules = list(manifest['certs']) + [row[0] for row in manifest['trees']]
    known = set(modules)
    root = manifest['root']
    if len(modules) != len(known) or root not in known:
        raise ValueError('invalid or duplicate generated module names')
    if any(Path(m).name != m for m in known):
        raise ValueError('expected flat generated module names')
    hashes, need, weights = {}, {}, {}
    for m in sorted(known):
        data = (proof / (m + '.lean')).read_bytes()
        hashes[m] = hashlib.sha256(data).hexdigest()
        need[m] = {line.split()[1] for line in data.decode().splitlines()
                   if line.startswith('import ')} & known
        # Approximate Lean cost by source size; minimum one unit/module.
        weights[m] = 1 + len(data) // 8192
    # A successful proof DAG is acyclic. Detect cycles before recursion.
    active, complete = set(), set()
    def validate(m: str) -> None:
        if m in active:
            raise ValueError(f'import cycle at {m}')
        if m in complete:
            return
        active.add(m)
        for dep in need[m]:
            validate(dep)
        active.remove(m)
        complete.add(m)
    for m in sorted(known):
        validate(m)

    cache: dict[str, set[str]] = {}
    def closure(m: str) -> set[str]:
        if m not in cache:
            seen = {m}
            for dep in need[m]:
                seen |= closure(dep)
            cache[m] = seen
        return cache[m]

    def split(m: str) -> set[str]:
        if len(closure(m)) <= target or not need[m]:
            return {m}
        return set().union(*(split(d) for d in sorted(need[m])))

    frontier = set().union(*(split(d) for d in sorted(need[root])))
    # Shared imports already contained in another frontier unit are not units.
    redundant = set().union(*(closure(m) - {m} for m in frontier)) & frontier
    frontier -= redundant
    covered = set().union(*(closure(m) for m in frontier))
    reachable = closure(root)
    # Oversized ancestors (especially the root) belong to the FINAL assembly.
    # Putting any of them into a shard would recursively reintroduce the DAG.
    deferred = reachable - covered
    unreachable = known - reachable
    if root not in deferred or covered & (deferred | unreachable):
        raise AssertionError('invalid partition')

    def cost(ms: set[str]) -> int:
        return sum(weights[m] for m in ms)
    bins: list[list[str]] = [[] for _ in range(count)]
    selected: list[set[str]] = [set() for _ in range(count)]
    for m in sorted(frontier, key=lambda m: (-cost(closure(m)), m)):
        c = closure(m)
        i = min(range(count), key=lambda i: (cost(selected[i] | c), -len(selected[i] & c), i))
        bins[i].append(m)
        selected[i] |= c
    if set().union(*selected) != covered:
        raise AssertionError('incomplete partition')
    for ms in selected:
        if any(not need[m] <= ms for m in ms):
            raise AssertionError('shard is not dependency closed')

    return {
        'format': 2,
        'root': root,
        'shard_count': count,
        'target_modules': target,
        'manifest_sha256': hashlib.sha256(manifest_bytes).hexdigest(),
        'source_sha256': hashes,
        'frontier_count': len(frontier),
        'deferred_modules': sorted(deferred),
        'unreachable_modules': sorted(unreachable),
        'shards': [{'index': i, 'roots': sorted(bins[i]),
                    'estimated_cost': cost(ms), 'unique_modules': len(ms),
                    'selected_modules': sorted(ms)}
                   for i, ms in enumerate(selected)],
    }
