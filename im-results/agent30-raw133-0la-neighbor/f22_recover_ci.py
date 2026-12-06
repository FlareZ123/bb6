#!/usr/bin/env python3
"""Recover only failed F22 bank X03/015, then consume accepted sibling artifacts."""
import hashlib,json,os,sys,zipfile
from pathlib import Path
import join5_ci as base
import grouped_f22_ci as f
import grouped_ci as g
HERE=Path(__file__).resolve().parent
PINS=HERE/"f22-recover-pins.json"
pins=json.loads(PINS.read_text())
src=Path("/tmp/grouped-src")
def fetch_raw(pin,dest):
    run,artifact,digest,job=pin
    repo=os.environ["GITHUB_REPOSITORY"]
    def api(path):return json.loads(base.run("gh","api",f"repos/{repo}/{path}",stdout=-1).stdout)
    meta=api(f"actions/artifacts/{artifact}")
    receipt=api(f"actions/jobs/{job}")
    assert receipt["run_id"]==run and receipt["conclusion"]=="success"
    assert meta["workflow_run"]["id"]==run and meta["digest"]=="sha256:"+digest and not meta["expired"]
    dest.mkdir(parents=True,exist_ok=True)
    archive=dest.parent/f"f22-{artifact}.zip"
    with archive.open("wb") as stream:base.run("gh","api",f"repos/{repo}/actions/artifacts/{artifact}/zip",stdout=stream)
    with archive.open("rb") as stream:assert hashlib.file_digest(stream,"sha256").hexdigest()==digest
    with zipfile.ZipFile(archive) as z:
        assert all(not Path(n).is_absolute() and ".." not in Path(n).parts for n in z.namelist())
        z.extractall(dest)
    archive.unlink()
def prepare():
    fetch_raw(pins["source"],src)
    p=g.load(src)
    assert p["family"]=="f22"
    bank=src/"03/Raw133A10F22X03Far015.lean"
    assert p["branches"]["03"]["parts"]["04"]==[bank.name]
    assert "theorem safe0027" in bank.read_text()
    base.run("node",HERE/"replace_f22_bank13.cjs",bank)
    return p
def repair():
    p=prepare()
    base.PINS.update({k:v for k,v in pins.items() if k!="source"})
    core=Path("/tmp/grouped-core")
    base.fetch_pin("core",core)
    inputs=Path("/tmp/f22-child-inputs")
    inputs.mkdir(parents=True,exist_ok=True)
    for i in range(4):
        part=f"{i:02}";key="shard"+part
        # The exact original multi-root shard is checked again by join_child.
        base.PINS[key][3]=Path(p["branches"]["03"]["parts"][part][0]).stem
        base.fetch_pin(key,inputs/f"raw133-grouped-f22-03-shard-{part}")
    bank=src/"03/Raw133A10F22X03Far015.lean"
    g.compile_sources([bank],inputs/"raw133-grouped-f22-03-shard-04",[src/"03"],base.bundle(core),
       f.provenance("f22","03")+[PINS,Path(__file__),HERE/"replace_f22_bank13.cjs"],
       ["BB6.Agent10Raw133F22X03.sharedChecked0048"],jobs=1)
    g.join_child(src,core,"03",inputs,Path("/tmp/f22-child-merged"),Path("/tmp/f22-child"))
def parent():
    prepare()
    inputs=Path("/tmp/f22-parent-inputs")
    base.PINS.update({k:v for k,v in pins.items() if k!="source"})
    assert (inputs/"raw133-grouped-f22-child-03/manifest.json").is_file()
    for i in g.IDS:
        if i!="03":base.fetch_pin("child"+i,inputs/("raw133-grouped-f22-child-"+i))
    f.parent(src,inputs,Path("/tmp/f22-parent-merged"),Path("/tmp/f22-parent"))
if __name__=="__main__":
    {"repair":repair,"parent":parent}[sys.argv[1]]()
