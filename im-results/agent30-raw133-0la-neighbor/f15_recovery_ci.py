#!/usr/bin/env python3
"""Resume only interrupted F15 branches, replacing one enormous FAR check by a theorem."""
import hashlib,json,os,re,shutil,subprocess,sys,zipfile
from pathlib import Path
import grouped_ci as g
import join5_ci as b
HERE=Path(__file__).resolve().parent
PINS=HERE/"f15-recovery-pins.json"
pins=json.loads(PINS.read_text())
SRC=Path("/tmp/grouped-src")
TMP=Path("/tmp/f15-recovery")
OUT=Path("/tmp/f15-out")
WRAP=HERE/"f15-recovery-wrapper.lean.txt"
def sha(path):
    with path.open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
def fetch(key,dest):
    aid,digest=pins[key]
    dest.mkdir(parents=True,exist_ok=True)
    z=dest.parent/(dest.name+".zip")
    with z.open("wb") as f:
        subprocess.run(["gh","api",f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{aid}/zip"],stdout=f,check=True)
    assert sha(z)==digest,(key,"archive digest")
    with zipfile.ZipFile(z) as f:
        assert all(not Path(n).is_absolute() and ".." not in Path(n).parts for n in f.namelist())
        f.extractall(dest)
    z.unlink()
    print("PIN",key,aid,flush=True)
def source():
    fetch("source",SRC)
    p=SRC/"18"/"Raw133A10F15X18Far017.lean"
    old=p.read_text();new=WRAP.read_text()
    assert re.search(r"^def table0060 .*?$",old,re.M).group()==re.search(r"^def table0060 .*?$",new,re.M).group()
    assert "theorem safe0060" in old and "theorem safe0060" in new
    p.write_text(new)
    return g.load(SRC)
def merge(inputs,dest):
    count=len(list(inputs.rglob("manifest.json")))
    b.run("python3","tools/merge_lean_closure_manifests.py",inputs,"--expected-manifests",count,"--hardlink","--output-dir",dest/"compiled","--manifest",dest/"manifest.json")
def copied_sources(inputs):
    dirs=[]
    for manifest in sorted(inputs.rglob("manifest.json")):
        obj=b.bundle(manifest.parent)[1]
        for entry in json.loads(manifest.read_text())["modules"]:
            path=obj/(entry["module"].replace(".","/")+".lean")
            assert path.is_file() and sha(path)==entry["source_sha256"],path
        dirs.append(obj)
    return dirs
def compile(roots,inputs,extra,names,jobs=4):
    merge(inputs,TMP/"merged")
    return g.compile_sources(roots,OUT,extra+copied_sources(inputs),b.bundle(TMP/"merged"),[PINS,Path(__file__),WRAP],names,jobs=jobs)
def prep(move):
    plan=source();inputs=TMP/"inputs"
    fetch("core",inputs/"core")
    for part in ("00","01","02"): fetch(move+"-"+part,inputs/part)
    roots=[SRC/move/f for part in ("00","01","02") for f in plan["branches"][move]["parts"][part]]
    names=[]
    if move=="18":
        fetch("ones",inputs/"ones")
        roots.append(SRC/move/"Raw133A10F15X18Far017.lean")
        names=["BB6.Agent10Raw133F15X18.safe0060"]
    data=compile(roots,inputs,[SRC/move],names)
    expected={f.stem for f in roots if f.name!="Raw133A10F15X18Far017.lean"}
    assert expected<=set(data["precompiled_core"]["reused_modules"])
def kids(move,group):
    plan=source();inputs=Path("/tmp/f15-stage")
    roots=sorted((SRC/move).glob(f"*Kid{move}S*.lean"))[int(group)::4]
    assert roots
    names=[plan["branches"][move]["namespace"]+"."+m for p in roots for m in re.findall(r"^#print axioms (\w+)$",p.read_text(),re.M)]
    compile(roots,inputs,[SRC/move],names)
def child(move):
    plan=source();inputs=Path("/tmp/f15-stage")
    root=SRC/move/(plan["branches"][move]["root"]+".lean")
    data=compile([root],inputs,[SRC/move],[plan["branches"][move]["theorem"]],jobs=2)
    assert {f.stem for f in (SRC/move).glob(f"*Kid{move}S*.lean")}<=set(data["precompiled_core"]["reused_modules"])
def parent():
    plan=source();inputs=Path("/tmp/f15-stage")
    for move in g.IDS:
        if move not in ("18","22"):
            key="raw133-grouped-f15-child-"+move
            fetch(key,inputs/key)
    for key in ("four","six","double","phase"):fetch(key,inputs/key)
    ns="BB6.Agent10Raw133F15Closed."
    data=compile([HERE/"Agent10Raw133F15Closed.lean"],inputs,[SRC/m for m in g.IDS],
        ["BB6.Agent10Raw133F15.children","BB6.Agent10Raw133F15.cover_of_remaining"]+[ns+x for x in ("fine_exact","fine_reverse","fine_discharge","cover")],jobs=2)
    assert {plan["branches"][m]["root"] for m in g.IDS}<=set(data["precompiled_core"]["reused_modules"])
    print("F15 exact parent Cover, all 25^5 labelled completions",flush=True)
if __name__=="__main__":
    globals()[sys.argv[1]](*sys.argv[2:])
