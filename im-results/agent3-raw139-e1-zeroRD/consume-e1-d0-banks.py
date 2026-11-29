#!/usr/bin/env python3
"""Authenticate and consume eight or fourteen accepted exact source closures."""
from pathlib import Path
import hashlib, json, os, re, shutil, subprocess, sys, zipfile
ROOT=Path.cwd()
OUT=Path(sys.argv[1]).resolve()
OUT.mkdir(parents=True,exist_ok=True)
B=OUT/"banks"
B.mkdir(exist_ok=True)
P=ROOT/"im-results/agent3-raw139-e1-zeroRD"
mode = sys.argv[2] if len(sys.argv) == 3 else ""
if mode not in ("", "--five", "--full"):
    raise SystemExit("expected optional mode --five or --full")
full = mode == "--full"
five = mode in ("--five", "--full")
# Accepted producer artifact IDs, exact ZIP hashes, native code and bound.
PINS=[
(15315115020,"b879ef2b78ad7a0c69ca1357a90d72f9ed430c4a0366db573a0d887df57df5d9",22,None,""),
(15188645129,"cbf3f2dd1308664cd18f58fe43d0c5986dc0c3d9c8a54888293b68ffda288313",0,4653,"ZeroLA"),
(15186115539,"3a134c62027b9bc30cdf29beabb958f4f5c9ec491517c3fbb1d9fa615b3cecf6",7,435,"OneRB"),
(15185130885,"c7658fa57930844d7f27d6e073106b6c89ab13aafd72b0ed8c0dbbd5705984ca",13,679,"ZeroRD"),
(15223965605,"d8f73764cb912945de86323ed522d4960131a19ac8778a606a4464b1080d656f",16,456,"ZeroLE"),
(15184991336,"ce7467bb20c0fffb792c9972f63abe18b98a9ac6bbfffb6a949d816fd95a74ce",17,533,"ZeroRE"),
(15223957278,"d1b517a771b6e93300aa1f63af25c27a760c68fc9e4ce0d0532260a981544fb8",21,394,"ZeroRF"),
(15318953019,"cbf68eb8310e69c8f3c72385314a268fcd3dd5e614daa2f0a8f2ae0171842ccb",23,8543,"D0RF1Aggregate"),
]
if five:
    PINS += [
        (15322737775,"bf7b5f2004d0621f5755620eb8cea9f2183188270ca22784d477de91810fb34b",1,282,"ZeroRA"),
        (15322848126,"9af9d6c1efcae67f7e7298a6369184940da347a315b99e3f7b1b923aa858b0fb",5,1064,"ZeroRB"),
        (15324025897,"a440f99432dcf82b567a0577965811590864424e54bd6732f980b3e2fc309412",6,580,"OneLB"),
        (15322881056,"0e1a8930880f387a31790c01a03fbd8d7c270dae30ce0ab1f0c92c104b4a0baa",9,350,"ZeroRC"),
        (15322059880,"8d6cefa2996de30bba299b72a6f9ffdeaf7801e16ae01802410e339b0e64cec5",11,272,"OneRC"),
        (15323967795,"eb36ad1809ed30bdfc1af8cc57a08973bdc577bc01391ad506639dc9b31378f0",18,4581,"OneLE"),
    ]
if full:
    PINS += [
        (15328704605,"cef42b40c49a2a549624e4c573beaf8aeae5c61811da41e9e203e05b2d3fb4c3",2,13621,"OneLA"),
        (15328082453,"7ec83a0b9cf521880200378f6d76931f4514591575d9a2fafc6e39a6c8d9d1a9",3,3971,"OneRA"),
        (15328871557,"dc9f7cd54af7d47b36f594782a8d5df9448d48eaa182d5d0120b980dfeb701bc",4,16788,"ZeroLB"),
        (15326812204,"f93cb0f68cb229b75553386c5e9d9631c797d824c4e60339e60b2bb1d200cb86",19,2188,"OneRE"),
        (15327908510,"073ed4dac475b367da88022d1293515c4eb63ae6e5850ec93070c47d539dcc0c",20,4011,"ZeroLF"),
    ]
def sha(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
lean=Path(subprocess.check_output(["lean","--print-prefix"],text=True).strip())/"bin/lean"
assert sha(lean)=="db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
merged=B/"objects";merged.mkdir(exist_ok=True)
sources_dir=B/"sources";sources_dir.mkdir(exist_ok=True)
records={};source_paths={};receipts=[]
base_manifest=None
source_revisions=set()
all_roots={}
all_provenance={}
for aid,pin,code,bound,suffix in PINS:
    dest=B/str(aid);dest.mkdir(exist_ok=True)
    z=B/f"{aid}.zip"
    with z.open("wb") as f:
        subprocess.run(["gh","api",f"repos/FlareZ123/bb6/actions/artifacts/{aid}/zip"],stdout=f,check=True)
    assert sha(z)==pin,(aid,"zip hash")
    with zipfile.ZipFile(z) as f:f.extractall(dest)
    z.unlink()
    manifests=list(dest.rglob("manifest.json"))
    if suffix=="D0RF1Aggregate":
        candidates=[p for p in manifests
                    if json.loads(p.read_text()).get("claim",{}).get("theorem")=="BB6.Agent3D0RF1Aggregate.parent_cover"]
        assert len(candidates)==1,(aid,manifests)
        manifest=candidates[0]
    else:
        assert len(manifests)==1,(aid,manifests)
        manifest=manifests[0]
    m=json.loads(manifest.read_text())
    if base_manifest is None:
        base_manifest=m
    source_revisions.update(x for x in m.get("source_revisions",[]) if x)
    if m.get("proof_source_revision"):
        source_revisions.add(m["proof_source_revision"])
    for root in m.get("roots",[]):
        all_roots[(root.get("module",""),root.get("source_sha256",""))]=root
    for item in m.get("provenance_inputs",[]):
        all_provenance.setdefault(item.get("path",""),set()).add(item.get("sha256",""))
    assert m["lean_binary"]["sha256"]==sha(lean)
    if suffix=="D0RF1Aggregate":
        assert json.loads(m["claim"]["parent_table"])==[7,24,11,24,14,24,23,16,24,13,24,24]
        assert m["claim"]["weighted_bound"]==8543
        assert m["claim"]["theorem"]=="BB6.Agent3D0RF1Aggregate.parent_cover"
        log=next(dest.rglob("compile.log"))
        assert "'BB6.Agent3D0RF1Aggregate.parent_cover' depends on axioms: [propext, Classical.choice, Quot.sound]" in log.read_text()
    elif bound is not None:
        assert json.loads(m["claim"]["parent_table"])==[7,24,11,24,14,24,code,16,24,13,24,24]
        assert m["claim"]["weighted_bound"]==bound
        assert m["claim"]["theorem"]==f"BB6.Agent3Raw139E1ZeroRDD0{suffix}.weighted"
    else:
        assert m["claim"]["theorem"]=="BB6.Agent3D0LF1Aggregate.parent_champion_cover"
    if five and (code in (1,5,6,9,11,18) or (full and code in (2,3,4,19,20))):
        log=next(dest.rglob("log"))
        name=m["claim"]["theorem"]
        s=log.read_text()
        match=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",s)
        if match:
            assert {a.strip() for a in match.group(1).split(",") if a.strip()} <= {"propext","Classical.choice","Quot.sound"}, (aid,name)
        else:
            assert "'"+name+"' does not depend on any axioms" in s, (aid,name)
    srcs={}
    for p in dest.rglob("*.lean"):srcs.setdefault(p.stem,[]).append(p)
    objs={}
    for p in dest.rglob("*.olean"): objs.setdefault(p.name,[]).append(p)
    for row in m["modules"]:
        mod=row["module"]
        candidates=objs.get(Path(row["olean_path"]).name,[])
        p=next((q for q in candidates if sha(q)==row["olean_sha256"]),None)
        assert p is not None,(aid,mod,"object",row["olean_sha256"],[str(q) for q in candidates])
        if mod in records:
            assert row["module_identity_sha256"]==records[mod]["module_identity_sha256"],(aid,mod,"identity")
            continue
        candidates=srcs.get(mod.split(".")[-1],[])+[ROOT/row["source_path"],P/(mod+".lean")]
        src=next((p for p in candidates if p.is_file() and sha(p)==row["source_sha256"]),None)
        assert src is not None,(aid,mod,"source")
        source_paths[mod]=str(src)
        source_target=sources_dir/(mod.replace(".","/")+".lean")
        source_target.parent.mkdir(parents=True,exist_ok=True)
        if source_target.exists():
            assert sha(source_target)==row["source_sha256"],(aid,mod,"source collision")
        else:
            shutil.copy2(src,source_target)
        records[mod]=row
        target=merged/row["olean_path"];target.parent.mkdir(parents=True,exist_ok=True)
        os.link(p,target)
    receipts.append({"artifact_id":aid,"zip_sha256":pin,"manifest_sha256":sha(manifest),"claim":m["claim"]})
    print("Authenticated",aid,len(m["modules"]),"modules",flush=True)
    # The unique objects have hard links in merged; release duplicate extraction space.
    shutil.rmtree(dest)
if full:
    assert len(PINS)==19,(len(PINS),PINS)
    assert base_manifest is not None
    merged_manifest=dict(base_manifest)
    merged_manifest["label"]="merged exact source closures for all 19 Raw139 E1=0RD child Covers"
    merged_manifest["artifact_name"]="raw139-e1-zeroRD-authenticated-child-closures"
    merged_manifest["source_revisions"]=sorted(source_revisions)
    merged_manifest["modules"]=[records[name] for name in sorted(records)]
    merged_manifest["module_count"]=len(records)
    merged_manifest["roots"]=[all_roots[k] for k in sorted(all_roots)]
    merged_manifest["provenance_inputs"]=[
        {"path":path,"sha256":next(iter(digests))}
        for path,digests in sorted(all_provenance.items()) if len(digests)==1
    ]
    merged_manifest["provenance_variants"]=[
        {"path":path,"variants":[{"sha256":digest} for digest in sorted(digests)]}
        for path,digests in sorted(all_provenance.items()) if len(digests)>1
    ]
    merged_manifest["claim"]={"theorem":None,"parent_table":None,"weighted_bound":None}
    merged_manifest["workflow"]={"name":"merged accepted Raw139 E1=0RD source closures","run_id":None,"run_attempt":None,"workflow_head_sha":None}
    merged_manifest["proof_source_revision"]=None
    merged_manifest["precompiled_core"]=None
    precompiled_manifest=B/"merged-manifest.json"
    precompiled_manifest.write_text(json.dumps(merged_manifest,indent=2,sort_keys=True))
    cmd=[
        sys.executable,"tools/lean_compile_closure.py",
        "--workdir",str(OUT/"compiled"),"--jobs","2",
        "--manifest",str(OUT/"manifest.json"),
        "--source-root",str(sources_dir),
        "--precompiled-manifest",str(precompiled_manifest),
        "--precompiled-dir",str(merged),
        "--override","BlockFAR=im-results/agent13-block-far/BlockFAR.lean",
        "--override","RootShift=im-results/agent8-coverage-contract/RootShift.lean",
        "--override","SparseZipper=im-results/agent50-weighted-tnf-pilot/SparseZipper.lean",
        "--override","Symmetry=im-results/agent8-coverage-contract/Symmetry.lean",
        "--override","Frontier=im-results/agent8-coverage-contract/Frontier.lean",
        "--override","PackedPrefixAudit=im-results/agent48-prefix-audit/PackedPrefixAudit.lean",
        "--label","Raw139 E1=0RD exact parent Cover at the champion score",
        "--theorem","BB6.Agent3Raw139E1ZeroRDD0Full.champion_cover",
        "--parent-table","[7,24,11,24,14,24,24,16,24,13,24,24]",
        "--artifact-name","raw139-e1-zeroRD-full-parent-source",
        "--provenance-input",str(Path(__file__).resolve()),
        str(P/"Raw139E1ZeroRDD0Full.lean"),
    ]
    for mod in sorted(records):
        exact_source=sources_dir/(mod.replace(".","/")+".lean")
        cmd.extend(["--override",f"{mod}={exact_source}"])
    subprocess.run(cmd,check=True)
    shutil.copy2(precompiled_manifest,OUT/"merged-manifest.json")
    (OUT/"producer-receipts.json").write_text(json.dumps(receipts,indent=2))
    print("Compiled full exact E1=0RD parent Cover; 19 authenticated producer banks",flush=True)
    raise SystemExit(0)

env=os.environ.copy();env["LEAN_PATH"]=str(merged)
modules = ["Raw139E1ZeroRDD0Split","Raw139E1ZeroRDD0Half"]
if five: modules.append("Raw139E1ZeroRDD0Five")
for mod in modules:
    subprocess.run([str(lean),"-o",str(merged/(mod+".olean")),str(P/(mod+".lean"))],env=env,check=True)
    (OUT/(mod+".olean")).write_bytes((merged/(mod+".olean")).read_bytes())
    (OUT/(mod+".lean")).write_bytes((P/(mod+".lean")).read_bytes())
(OUT/"producer-receipts.json").write_text(json.dumps(receipts,indent=2)+"\n")
print(f"Compiled {5 if five else 11}-residual exact parent join; {len(PINS)} authenticated producer banks",flush=True)
