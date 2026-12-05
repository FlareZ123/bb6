#!/usr/bin/env python3
"""Discard any generated module without a complete logged kernel axiom report.

Only use on an immutable cancelled CI artifact pinned by run id, revision and
archive hash. The existing closure tool independently checks copied source
identity and dependency closure before accepting any surviving object.
"""
import pathlib, re, sys
generated, compiled, audit = map(pathlib.Path, sys.argv[1:4])
name = sys.argv[4]
prefix = "Raw0E0" + name
ns = "BB6.Agent50Raw0E0." + name + "."
log = audit.read_text()
kept = discarded = missing = 0
for source in generated.glob(prefix + "*.lean"):
    obj = compiled / (source.stem + ".olean")
    if not obj.is_file():
        missing += 1
        continue
    queries = re.findall(r"^#print axioms (\S+)\s*$", source.read_text(), re.M)
    # stdout is captured by compile_one and emitted only once lean exits.
    if not queries or not all("'" + ns + query + "'" in log for query in queries):
        obj.unlink()
        discarded += 1
    else:
        kept += 1
assert kept, "no completed generated modules from the old build"
print("RECOVERY_FILTER", name, "kept", kept, "discarded", discarded, "missing", missing, flush=True)
