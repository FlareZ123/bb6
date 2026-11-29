#!/usr/bin/env python3
"""Recover exact generated source/objects from two completed kernel builds.

The final wrappers failed only at Lean's input-root check.  Bind each recovery
to the producer ZIP digest and require all generated modules and objects.
Never extract arbitrary ZIP paths or fall back to another producer.
"""
import hashlib
import pathlib
import re
import sys
import zipfile

SPECS = {
    "lf": ("6f69aa4654c557439168f6d6fcfadd858293249e2c66efeb2bc2314433cb969e",
           "raw132-rfle-1lf/tools/proof1LF/", "Raw132RFLELF", 302),
    "lc": ("cad71032428bd864856871e38f735d4a9b2981e1fa1ec6f4f8649762dee2bbab",
           "raw132-branch/proof/", "Raw132RFLC", 1057),
}

def digest(p):
    with p.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def recover(kind, archive, output):
    sha, suffix, prefix, count = SPECS[kind]
    if digest(archive) != sha:
        raise ValueError("unexpected ZIP digest: " + kind)
    output.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        roots = {n[:-len("order.txt")] for n in names if n.endswith(suffix + "order.txt")}
        if len(roots) != 1:
            raise ValueError(f"expected exactly one generated proof directory: {roots}")
        source = roots.pop()
        entries = {}
        for n in names:
            if not n.startswith(source):
                continue
            filename = n[len(source):]
            if not re.fullmatch(re.escape(prefix) + r"[A-Za-z0-9_]*\.(?:lean|olean(?:\.(?:private|server))?|ilean|ir)", filename):
                continue
            if filename in entries:
                raise ValueError("duplicate ZIP module " + filename)
            entries[filename] = z.read(n)
        modules = {n[:-5] for n in entries if n.endswith(".lean")}
        if len(modules) != count or prefix + "Root" not in modules:
            raise ValueError(f"source count: {len(modules)} expected {count}")
        for module in modules:
            if module + ".olean" not in entries:
                raise ValueError("missing compiled module " + module)
        for filename, data in entries.items():
            (output / filename).write_bytes(data)
        if kind == "lf":
            # These two hard leaves are generated outside the proof subdirectory.
            harddir = output.parent / "hard"
            harddir.mkdir(exist_ok=True)
            for module in ("Raw132Hard1846", "Raw132Hard2217"):
                for ext in (".lean", ".olean", ".olean.private", ".olean.server", ".ilean", ".ir"):
                    name = source.removesuffix("proof1LF/") + module + ext
                    if name in names:
                        (harddir / (module + ext)).write_bytes(z.read(name))
                    elif ext in (".lean", ".olean"):
                        raise ValueError("missing hard module " + name)
        manifest = output / "sources.sha256"
        manifest.write_text("".join(f"{hashlib.sha256(entries[n]).hexdigest()}  {n}\n" for n in sorted(entries) if n.endswith(".lean")))
    print(f"Recovered {count} checked source modules from {kind}; ZIP {sha}")

if __name__ == "__main__":
    recover(sys.argv[1], pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3]))
