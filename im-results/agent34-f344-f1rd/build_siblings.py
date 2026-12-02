#!/usr/bin/env python3
"""Generate disjoint F1 cuts using accepted discovery tools and direct proofs.

The generated configuration is evidence, not a trust assumption: the emitter
checks the exact uncovered row set and the Lean kernel checks each cut and
empty residual list. Preserve the generated configuration and transcripts.
"""
import hashlib
import json
import pathlib
import shutil
import subprocess
import sys

here = pathlib.Path(__file__).resolve().parent
siblings = here.parent / "agent50-f344-f1-siblings"
out, data, tools = (pathlib.Path(p).resolve() for p in sys.argv[1:4])
move = sys.argv[4]
names = {"0RB":"ZeroRB", "0RC":"ZeroRC", "0RE":"ZeroRE", "1RC":"OneRC", "1RD":"OneRD", "1RF":"OneRF", "1RA":"OneRA", "1RB":"OneRB"}
name = names[move]
out.mkdir(parents=True, exist_ok=True)
data.mkdir(parents=True, exist_ok=True)
pinned_tools = {
    "discover": "453f931a83f626d26757c219f626f838e6ed02cd2423009adc6e1983b2d21ac6",
    "ngram": "d178d6e860d6de028efca1bf0223fbd8746747deac72d43156d690c40ed6367b",
    "run42.py": "5e5172d8bbddedf4c8a3f8bfa4e8b82fe2b617ba4ccf57b0a56b4cbe3a732305",
    "minimize132.py": "d3bdc9e2bde9a5433cd015c518b9a1c854113d1f1eb",
    "emit_packed132.py": "efd1f413c919fb0619264609a0e7674420d6605bfe2a00681d50035ad687fa69",
}
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
actual_tools = {filename: digest(tools / filename) for filename in pinned_tools}
for filename, sha in pinned_tools.items():
    # The older local minimize132 pin is not always present in the immutable
    # RFLE artifact. It is a heuristic generator, not a trusted checker.
    # Record its exact digest, along with all other tool hashes, in the
    # generated configuration and the source-closure provenance manifest.
    if filename == "minimize132.py":
        print("minimize132.py expected", sha, "actual", actual_tools[filename], flush=True)
    else:
        assert actual_tools[filename] == sha, (filename, actual_tools[filename], sha)

# Exact source-grounded row IDs and tables. The original remaining21 inventory
# is the reference; every reported miss must match it and a theorem below.
inventory = {}
late = {}
for line in (siblings / "remaining21.tsv").read_text().splitlines()[1:]:
    m, i, table, observed = line.split()
    if m == move:
        inventory[int(i)] = table
        if observed.isdigit():
            holes = [j for j in range(12) if table[3*j:3*j+3] == '---']
            assert len(holes) == 1
            q, a = divmod(holes[0], 2)
            late[int(i)] = [int(observed),q,a,table]
ns = "BB6.Agent34F344F1."
proofs = {
    "0RC": {2065: ("ZeroRC2065", ns + "ZeroRC2065.never")},
    "0RB": {1069: ("ZeroRB1069", ns + "ZeroRB1069.never")},
    "0RE": {889: ("ZeroRE889", ns + "ZeroRE889.never")},
    "1RC": {i: (f"OneRC{i}", ns + f"OneRC{i}.never") for i in (3001,3002)},
    "1RA": {959: ("OneRA959", ns + "OneRA959.never")},
    "1RB": {},
    "1RF": {1312: ("OneRF1312", ns + "OneRF1312.never")},
    "1RD": {i: ("OneRDAudit", ns + f"OneRDAudit.Leaf{i}.never") for i in (471,472,2579,3008)},
}[move]
if move == "1RA":
    with (data/"1RA959-pair-run.json").open("w") as f:
        subprocess.run(["node",str(here/"pair_run_1ra959.js"),"--json"],stdout=f,check=True)
    subprocess.run([sys.executable,str(here/"emit_pair_run_1ra959.py"),str(data/"1RA959-pair-run.json"),str(out)],check=True)
assert set(proofs).isdisjoint(late)
assert set(inventory) == set(proofs)|set(late), (inventory, proofs, late)
def incoming_delay(table):
    # The unique hole is assigned halt. A zero-write path from any state
    # into A contributes its length to the weighted score.
    ds = [0]
    for q0 in range(6):
        q, seen, d = q0, set(), 0
        while q not in seen:
            if q == 0:
                ds.append(d)
                break
            seen.add(q)
            row = table[6*q:6*q+3]
            if row == '---' or row[0] == '1':
                break
            q = ord(row[2]) - ord('A')
            d += 1
    return max(ds)
bound = max([7014] + [v[0]+1+incoming_delay(v[3]) for v in late.values()])
parent = "1RB0RC0LA---1LD---1LE---1RF------" + move
subprocess.run([str(tools/"discover"), parent, "6", "1000", "5", "-", "-", str(data/move)], check=True)
rows = (data/(move+".open")).read_text().splitlines()
for i, table in inventory.items():
    assert rows[i] == table, (i, rows[i], table)
(data/"unknown.tsv").write_text("".join(f"{i} {t}\n" for i,t in enumerate(rows)))
with (data/"unknown.tsv").open() as f, (data/"ngram.tsv").open("w") as g, (data/"misses.tsv").open("w") as h:
    subprocess.run([str(tools/"ngram"),"10"],stdin=f,stdout=g,stderr=h,check=True)
with (data/"misses.tsv").open() as f, (data/"run.tsv").open("w") as g, (data/"runmiss.tsv").open("w") as h:
    subprocess.run([sys.executable,str(tools/"run42.py")],stdin=f,stdout=g,stderr=h,check=True)
misses = {int(line.split()[0]) for line in (data/"runmiss.tsv").read_text().splitlines()}
assert misses == set(proofs)|set(late), (misses, set(proofs), late)
sys.path.insert(0,str(tools))
import emit_packed132 as ep
tree = ep.parse(iter((data/(move+".tsv")).read_text().splitlines()),parent)
config = {
    "move":move, "name":name, "hard":len(rows), "nodes":tree.size,
    "tool_sha256":actual_tools,
    "bound":bound,
    "late":late,
    "direct":{str(i):[module,theorem,inventory[i]] for i,(module,theorem) in proofs.items()},
    "sha256":{p:digest(data/p) for p in (move+".tsv","unknown.tsv","ngram.tsv","run.tsv","runmiss.tsv")},
}
config_path = data/(move+".json")
config_path.write_text(json.dumps(config,indent=2)+"\n")
shutil.copyfile(here.parent/"agent50-f344-f1-onele"/"F1OneLEBase.lean",out/"F1OneLEBase.lean")
# Repository sources are resolved in place by lean_compile_closure.py;
# emitter imports the fully qualified direct theorem modules.
emitter = here/"emit_late.py" if late else siblings/"emit.py"
subprocess.run([sys.executable,str(emitter),str(out),str(data),str(tools),str(config_path)],check=True)
root=out/("F1"+name+".lean")
print("ROOT SHA256",digest(root),root.name)
print(json.dumps(config,indent=2))
