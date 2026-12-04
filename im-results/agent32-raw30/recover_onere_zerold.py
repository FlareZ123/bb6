#!/usr/bin/env python3
"""Repair exact old 0LD DAG without replaying 44 successful shards.

Old complete shards are authenticated against the exact old source and
partition BEFORE any source repair. Only uncompiled modules may change.
The two repairs are a literal table-name correction and elaboration
resource limits, not an alteration to the root Cover statement.
"""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys, zipfile

ROOT = Path("/tmp/raw30")
REPO = "FlareZ123/bb6"
RUN = 47314656852
SOURCE = "7052794b3bb214e06aa52ac2b1d7a48da22ede6f"
CHILD = "OneREZeroLD"
BAD = {0, 1, 6, 36}

def api(path):
    return json.loads(subprocess.check_output(["gh","api",f"repos/{REPO}/{path}"]))

def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def download(row, dst):
    assert not row["expired"]
    want = row["digest"]
    assert re.fullmatch(r"sha256:[0-9a-f]{64}", want)
    with dst.open("wb") as out:
        subprocess.run(["gh","api",f"repos/{REPO}/actions/artifacts/{row['id']}/zip"],stdout=out,check=True)
    assert digest(dst) == want[7:], "archive digest mismatch"

def main():
    run = api(f"actions/runs/{RUN}")
    assert run["status"] == "completed" and run["display_title"] == f"Raw30 parallel {CHILD} source={SOURCE}"
    job_data = api(f"actions/runs/{RUN}/jobs?per_page=100&filter=latest")
    assert job_data["total_count"] <= 100
    good = {int(m.group(1)) for j in job_data["jobs"]
            if j["conclusion"] == "success" and (m := re.fullmatch(r"shard \((\d+)\)", j["name"]))}
    assert good == set(range(48)) - BAD, good
    data = api(f"actions/runs/{RUN}/artifacts?per_page=100")
    assert data["total_count"] <= 100
    rows = {x["name"]: x for x in data["artifacts"]}
    assert len(rows) == len(data["artifacts"])
    prep = rows["raw30-prepared-dag"]
    assert prep["id"] == 15831535384
    dst = Path("/tmp/raw30-repair-prepared.zip")
    download(prep,dst)
    with zipfile.ZipFile(dst) as z:
        names = [x for x in z.namelist() if Path(x).name == "raw30-prepared.tar.zst"]
        assert len(names) == 1
        with z.open(names[0]) as src, open("/tmp/raw30-repair-prepared.tar.zst","wb") as out:
            import shutil
            shutil.copyfileobj(src,out)
    dst.unlink()
    subprocess.run(["tar","--zstd","-xf","/tmp/raw30-repair-prepared.tar.zst","-C","/tmp"],check=True)
    Path("/tmp/raw30-repair-prepared.tar.zst").unlink()
    proof = ROOT/"proof"
    assert not list(proof.glob("*.olean"))
    # Reuse the exact old merger's digest, source, full partition, inventory
    # and duplicate checks; relax ONLY the condition that all 48 shards exist.
    # This separate repair path never calls a partial set a complete Cover.
    p = ROOT/"merge_dag_shards.py"
    s = p.read_text()
    old = 'if seen_indices != set(range(regenerated["shard_count"])):'
    assert s.count(old) == 1
    s = s.replace(old, 'if seen_indices != set(range(regenerated["shard_count"])) - {0, 1, 6, 36}:')
    old = 'for shard in regenerated["shards"] for m in shard["selected_modules"]'
    assert s.count(old) == 1
    s = s.replace(old, 'for shard in regenerated["shards"] if shard["index"] in seen_indices for m in shard["selected_modules"]')
    s = s.replace('MERGED_SHARDS_COMPLETE','MERGED_ACCEPTED_REPAIR_SHARDS')
    merger = ROOT/"merge_repair_shards.py"
    merger.write_text(s)
    shard_rows = [rows[f"raw30-{CHILD}-parallel-shard-{i}"] for i in sorted(good)]
    assert all(not x["expired"] and re.fullmatch(r"sha256:[0-9a-f]{64}",x["digest"]) for x in shard_rows)
    env = dict(os.environ,SOURCE_REF=SOURCE,CHILD=CHILD,COMPACT="true")
    subprocess.run([sys.executable,str(merger),str(proof),
                    ";".join(str(x["id"]) for x in shard_rows),
                    ";".join(x["digest"][7:] for x in shard_rows)],cwd=ROOT,env=env,check=True)
    receipt = json.loads((proof/"merged-shards.json").read_text())
    plan = receipt["partition"]
    compiled = {x.stem for x in proof.glob("*.olean")}
    assert compiled == {Path(x).stem for x in receipt["modules"]}
    allmods = set(plan["source_sha256"])
    assert compiled < allmods
    # Old merger retains files until exit. They are no longer needed.
    for p in ROOT.glob("shard-artifact-*.zip"):
        p.unlink()
    # Check that every already-compiled module imports only accepted
    # generated modules. All external base objects remain untouched.
    for m in compiled:
        p = proof/(m+".lean")
        assert digest(p) == plan["source_sha256"][m]
        deps = {l.split()[1] for l in p.read_text().splitlines() if l.startswith("import ")}
        assert deps & allmods <= compiled
    changes = []
    corrections = 0
    for m in sorted(allmods-compiled):
        p = proof/(m+".lean")
        assert digest(p) == plan["source_sha256"][m]
        s = p.read_text()
        # Correct the original literal R0's table alias: the actual checked
        # definition is named tab, and its never theorem already uses tab.
        old = "BB6.Agent32Raw30OneREZeroLDR0.table"
        corrections += s.count(old)
        new = s.replace(old,"BB6.Agent32Raw30OneREZeroLDR0.tab")
        # No accepted source or proposition is modified. Increase only the
        # elaborator depth limit on uncompiled generated modules.
        new = re.sub(r"(?m)^set_option maxRecDepth \d+$","set_option maxRecDepth 1000000",new)
        if new != s:
            before = digest(p)
            p.write_text(new)
            changes.append({"module":m,"old_sha256":before,"new_sha256":digest(p)})
    assert corrections > 0, "missing known R0 table-name defect"
    assert not (compiled & {x["module"] for x in changes})
    # Explicitly record repaired source bytes; the old receipt describes only
    # the unchanged imported objects, not a purported complete new shard set.
    (proof/"repair-receipt.json").write_text(json.dumps({
        "original_run":RUN,"original_source":SOURCE,"prepared_artifact":prep["id"],
        "prepared_digest":prep["digest"],"reused":len(compiled),
        "reused_shards":sorted(good),"missing_shards":sorted(BAD),
        "table_name_corrections":corrections,"source_changes":changes,
        "remaining_modules":sorted(allmods-compiled)
    },indent=2)+"\n")
    print(f"REPAIR_READY reused={len(compiled)} remaining={len(allmods-compiled)} corrected={corrections}",flush=True)

if __name__ == "__main__":
    main()
