#!/usr/bin/env python3
"""Root-driven, native .olean import indexing with exact project file selection."""
from __future__ import annotations

from collections import deque
from pathlib import Path
import json
import os
import re
import subprocess

REPO = Path(__file__).resolve().parents[1]
INDEX = REPO / "tools" / "Canonical37ObjectIndex.lean"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def module_rel(name):
    require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*", name),
            f"unsupported object module name: {name}")
    return name.replace(".", "/") + ".olean"


def lean_sysroot():
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require(version.startswith("Lean (version 4.36.0-rc2"), f"wrong Lean version: {version}")
    root = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    return root / "lib" / "lean", version


class Index:
    def __enter__(self):
        # The indexer imports only the pinned Lean standard library. The
        # project objects are read by explicit filesystem path, never imported.
        env = {**os.environ, "LEAN_PATH": ""}
        self.proc = subprocess.Popen(
            ["lean", "--run", str(INDEX)], cwd=REPO, env=env,
            stdin=subprocess.PIPE, stdout=subprocess.PIPE,
            text=True, bufsize=1)
        return self

    def query(self, path):
        path = str(Path(path).resolve())
        require("\n" not in path, "invalid index path")
        self.proc.stdin.write(path + "\n")
        self.proc.stdin.flush()
        line = self.proc.stdout.readline()
        require(line, f"native index exited while reading {path}")
        item = json.loads(line)
        require(item["path"] == path and isinstance(item["imports"], list),
                f"native index response mismatch: {path}")
        for dep in item["imports"]:
            module_rel(dep)
        return item

    def __exit__(self, kind, value, tb):
        if kind is not None:
            self.proc.kill()
        self.proc.stdin.close()
        status = self.proc.wait()
        if kind is None:
            require(status == 0, "native object index failed")


def reachable(root, locate, is_project, *, progress=None):
    """Call locate(name) lazily. It must return the exact project object path.

    The native object header, not a source approximation, supplies every
    direct import. A project import is resolved against the original linked
    import directory, with all other imports required in the pinned sysroot.
    """
    sysroot, version = lean_sysroot()
    queue = deque([root])
    seen = set()
    modules = {}
    std = set()
    with Index() as index:
        while queue:
            name = queue.popleft()
            if name in seen:
                continue
            seen.add(name)
            rel = module_rel(name)
            if not is_project(name):
                require((sysroot / rel).is_file(), f"unresolved native import: {name}")
                std.add(name)
                continue
            path = locate(name)
            require(path.is_file(), f"missing project object: {name}")
            require(not (sysroot / rel).is_file(), f"project shadows sysroot: {name}")
            item = index.query(path)
            modules[name] = {"imports": item["imports"], "declarations": item["declarations"]}
            queue.extend(item["imports"])
            if progress is not None and len(modules) % 1000 == 0:
                progress(len(modules), len(queue))
    require(root in modules, "root must be a project object")
    dependencies = {m: set(e["imports"]) & modules.keys() for m,e in modules.items()}
    incoming = {m: len(ds) for m,ds in dependencies.items()}
    reverse = {m: [] for m in modules}
    for m, ds in dependencies.items():
        for d in ds:
            reverse[d].append(m)
    ready = deque(m for m,n in incoming.items() if not n)
    count = 0
    while ready:
        m = ready.popleft()
        count += 1
        for successor in reverse[m]:
            incoming[successor] -= 1
            if incoming[successor] == 0:
                ready.append(successor)
    require(count == len(modules), "cyclic native project import graph")
    return modules, sorted(std), version
