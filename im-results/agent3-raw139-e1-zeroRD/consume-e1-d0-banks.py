#!/usr/bin/env python3
"""Authenticate and consume eight already accepted exact source closures."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, zipfile
ROOT=Path.cwd()
OUT=Path(sys.argv[1]).resolve()
OUT.mkdir(parents=True,exist_ok=True)
B=OUT/"banks"
B.mkdir(exist_ok=True)
P=ROOT/"im-results/agent3-raw139-e1-zeroRD"
# Accepted producer artifact IDs, exact ZIP hashes, native code and bound.
PINS=[
(15315115020,"b879ef2b78ad7a0c69ca1357a90d72f9ed430c4a0366db573a0d887df57df5d9",22,None,""),
(15188645129,"cbf3f2dd1308664cd18f58fe43d0c5986dc0c3d9c8a54888293b68ffda288313",0,4653,"ZeroLA"),
(15186115539,"3a134c62027b9bc30cdf29beabb958f4f5c9ec491517c3fbb1d9fa615b3cecf6",7,435,"OneRB"),
(15185130885,"c7658fa57930844d7f27d6e073106b6c89ab13aafd72b0ed8c0dbbd5705984ca",13,679,"ZeroRD"),
(15223965605,"d8f73764cb912945de86323ed522d4960131a19ac8778a606a4464b1080d656f",16,456,"ZeroLE"),
(15184991336,"ce7467bb20c0fffb792c9972f63abe18b98a9ac6bbfffb6a949d816fd95a74ce",17,533,"ZeroRE"),
(15223957278,"d1b517a771b6e93300aa1f63af25c27a760c68fc9e4ce0d0532260a981544fb8",21,394,"ZeroRF"),
(15077209414,"318091c8307b6368f86650e0614b87faa66514fb58bb4a69f9b94bc694b87b26",23,6250,"Agent14OneRF"),
]
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
lean=Path(subprocess.check_output(["lean","--print-prefix"],text=True).strip())/"bin/lean"
assert sha(lean)=="db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
merged=B/"objects";merged.mkdir(exist_ok=True)
records={};source_paths={};receipts=[]
for aid,pin,code,bound,suffix in PINS:
    dest=B/str(aid);dest.mkdir(exist_ok=True)
    z=B/f"{aid}.zip"
    with z.open("wb") as f:
        subprocess.run(["gh","api",f"repos/FlareZ123/bb6/actions/artifacts/{aid}/zip"],stdout=f,check=True)
    assert sha(z)==pin,(aid,"zip hash")
    with zipfile.ZipFile(z) as f:f.extractall(dest)
    z.unlink()
    manifests=list(dest.rglob("manifest.json"))
    assert len(manifests)==1,(aid,manifests)
    manifest=manifests[0];m=json.loads(manifest.read_text())
    assert m["lean_binary"]["sha256"]==sha(lean)
    if suffix == "Agent14OneRF":
        # This independent Agent14 producer is already original-source accepted.
        run=json.loads(subprocess.check_output(
            ["gh","api","repos/FlareZ123/bb6/actions/runs/45729425638"],text=True))
        assert run["conclusion"]=="success",(aid,run.get("conclusion"))
        claim=m["claim"]
        assert claim["theorem"]=="BB6.Agent14Raw139D0OneRF.all_completions_weighted"
        assert int(claim["weighted_bound"])==6250
        table=claim.get("parent_table")
        if isinstance(table,str): table=json.loads(table)
        if table is not None:
            assert table==[7,24,11,24,14,24,23,16,24,13,24,24],table
        root=dest/"imports"/"Raw139D0OneRFCover.lean"
        assert sha(root)=="6ca0dc341acf0aa3c54fb4e3ddbf277476829c6681d16b840ff85f5cf1cfccc5"
    elif bound is not None:
        assert json.loads(m["claim"]["parent_table"])==[7,24,11,24,14,24,code,16,24,13,24,24]
        assert m["claim"]["weighted_bound"]==bound
        assert m["claim"]["theorem"]==f"BB6.Agent3Raw139E1ZeroRDD0{suffix}.weighted"
    else:
        assert m["claim"]["theorem"]=="BB6.Agent3D0LF1Aggregate.parent_champion_cover"
    srcs={}
    for p in dest.rglob("*.lean"):srcs.setdefault(p.stem,[]).append(p)
    objs={p.name:p for p in dest.rglob("*.olean")}
    for row in m["modules"]:
        mod=row["module"];p=objs[Path(row["olean_path"]).name]
        assert sha(p)==row["olean_sha256"],(aid,mod,"object")
        if mod in records:
            assert row["module_identity_sha256"]==records[mod]["module_identity_sha256"],(aid,mod,"identity")
            continue
        candidates=srcs.get(mod.split(".")[-1],[])+[ROOT/row["source_path"],P/(mod+".lean")]
        src=next((p for p in candidates if p.is_file() and sha(p)==row["source_sha256"]),None)
        assert src is not None,(aid,mod,"source")
        source_paths[mod]=str(src)
        records[mod]=row
        target=merged/row["olean_path"];target.parent.mkdir(parents=True,exist_ok=True)
        os.link(p,target)
    receipt={"artifact_id":aid,"zip_sha256":pin,"manifest_sha256":sha(manifest),"claim":m["claim"]}
    if suffix == "Agent14OneRF": receipt["producer_run_id"]=45729425638
    receipts.append(receipt)
    print("Authenticated",aid,len(m["modules"]),"modules",flush=True)
env=os.environ.copy();env["LEAN_PATH"]=str(merged)
for mod in ("Raw139E1ZeroRDD0Split","Raw139E1ZeroRDD0Half"):
    subprocess.run([str(lean),"-o",str(merged/(mod+".olean")),str(P/(mod+".lean"))],env=env,check=True)
    (OUT/(mod+".olean")).write_bytes((merged/(mod+".olean")).read_bytes())
    (OUT/(mod+".lean")).write_bytes((P/(mod+".lean")).read_bytes())
(OUT/"producer-receipts.json").write_text(json.dumps(receipts,indent=2)+"\n")
print("Accepted 11-residual exact parent join; 8 authenticated producer banks",flush=True)
