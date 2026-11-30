#!/usr/bin/env python3
"""Original-source consume selected complete E0 branches of Raw36 D1=0RE.

One common generator pass names every FAR/stack producer exactly once,
avoiding identity collisions between the E0=0LE, E0=1LB and optional
E0=0LF candidate families. Every generated witness is rechecked by Lean.
All producer modules are checked by Lean; no candidate result is trusted.
"""
import argparse,base64,hashlib,io,json,lzma,os,shutil,subprocess,sys,tarfile,zipfile,tempfile,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
REPO=HERE.parents[1]
sys.path.insert(0,str(HERE))
import compose_accepted as base
from compose_direct10_child04 import read_parent_banks,run_lean,check_axioms
from emit_direct10_eight import MOVES

def run_lean(work,name):
    """Compile one module while emitting a heartbeat during silent kernel work."""
    env=dict(os.environ,LEAN_PATH=str(work))
    source=work/(name+".lean")
    assert source.is_file(),source
    started=time.monotonic()
    with tempfile.TemporaryFile(mode="w+t",encoding="utf-8") as stdout_file, \
         tempfile.TemporaryFile(mode="w+t",encoding="utf-8") as stderr_file:
        process=subprocess.Popen(
            ["lean","-o",name+".olean",name+".lean"],
            cwd=work,env=env,text=True,stdout=stdout_file,stderr=stderr_file)
        next_heartbeat=20
        while process.poll() is None:
            time.sleep(1)
            elapsed=time.monotonic()-started
            if elapsed>=next_heartbeat and process.poll() is None:
                print(f"HEARTBEAT: Lean still compiling {name}; elapsed {int(elapsed)}s",flush=True)
                next_heartbeat+=20
        returncode=process.wait()
        stdout_file.seek(0)
        stdout=stdout_file.read()
        stderr_file.seek(0)
        stderr=stderr_file.read()
    log=stdout+(("\\n"+stderr) if stderr else "")
    with (work/"direct10-source-build.log").open("a") as stream:
        stream.write("### "+name+"\\n"+log+"\\n")
    print("COMPILE",name,"returncode",returncode,flush=True)
    if stdout:
        print(stdout[-11000:],flush=True)
    if returncode:
        if stderr:
            print(stderr[-13000:],file=sys.stderr,flush=True)
        raise RuntimeError("source Lean rejected "+name)
    assert "sorryAx" not in stdout+stderr
    return stdout
LITERAL="1RB---_1RC1LC_0RD1RF_0LD0RE_1LB1RA_1RE0LF"
HARD_RF="1RB0LA_1RC---_0RD0LA_0LD0RE_0RF1RA_1LF1LC"
def main():
    a=argparse.ArgumentParser(description=__doc__)
    for name in ("census","far","structured","archives","work"):
       a.add_argument("--"+name,required=True,type=Path)
    a.add_argument("--zeroLF-search",type=Path)
    a.add_argument("--zeroRF-search",type=Path)
    a.add_argument("--bound",type=int,default=2004)
    p=a.parse_args()
    work=p.work.resolve()
    staging=work.with_name(work.name+"-inputs")
    staging.mkdir(parents=True,exist_ok=False)
    p.archives.resolve().mkdir(parents=True,exist_ok=True)
    census,fixture,child04=read_parent_banks(p)
    assert p.bound>=2004
    fixture["bound"]=p.bound
    keys=sorted(t.replace("_","") for t in census["opens"])
    hard=LITERAL.replace("_","")
    assert len(hard)==36 and hard in keys and hard[24:27]=="1LB"
    j=keys.index(hard)
    assert fixture["data"][j] is None
    assert len(child04)==13
    # Authenticate the exact E0=1LB open set against the archived census.
    # Counts may change when the exact source census is regenerated; the
    # invariant is that the targeted hard literal is the sole missing
    # candidate and every other key has a replayable FAR/stack witness.
    keys13={t.replace("_","") for t in census["opens"] if
           t.replace("_","")[24:27]=="1LB"}
    assert hard in keys13
    fixture["data"][j]=["r",6,9,5,1318]
    candidate_rows=[fixture["data"][keys.index(k)] for k in sorted(keys13)]
    assert all(v is not None for v in candidate_rows)
    assert len(keys13-{hard})==len(keys13)-1
    far13=sum(1 for v in candidate_rows if v[0]=="f")
    structured13=len(candidate_rows)-far13
    zeroLF_results=[]
    zeroLF_keys=set()
    if p.zeroLF_search is not None:
        report=json.loads(p.zeroLF_search.read_text())
        assert report["kind"]=="untrusted candidate search, NOT formal Cover"
        assert report["target"]=="Raw36 D1=0RE E0=0LF"
        expected_zeroLF={
          "1RB0LE_1RC1RA_0RD0RB_0LD0RE_0LF0LD_1LA---",
          "1RB0LE_1RC1RA_0RD0RB_0LD0RE_0LF0RD_1LA---",
          "1RB0RB_1RC0RF_0RD0RA_0LD0RE_0LF---_1LB1LE",
          "1RB0RC_1RC0RF_0RD0RA_0LD0RE_0LF---_1LB1LE",
          "1RB1LF_1RC0RF_0RD1RA_0LD0RE_0LF---_1LA0LA",
        }
        assert len(report["results"])==5
        assert {x["table"] for x in report["results"]}==expected_zeroLF
        zeroLF_keys={t for t in keys if t[24:27]=="0LF"}
        expected_zeroLF_keys={t.replace("_","") for t in expected_zeroLF}
        assert expected_zeroLF_keys<=zeroLF_keys
        # The five search targets must be exactly the still-missing leaves
        # after the authenticated FAR/structured candidate bank, not all
        # source-census leaves under this first-E0 move.
        missing_zeroLF={t for t in zeroLF_keys
                        if fixture["data"][keys.index(t)] is None}
        assert missing_zeroLF==expected_zeroLF_keys,missing_zeroLF
        for item in report["results"]:
            table=item["table"].replace("_","")
            assert table in zeroLF_keys
            assert isinstance(item["params"],list) and item["params"]
            assert item["params"][0] in ("r","m","p")
            assert isinstance(item["reachable"],int) and item["reachable"]>0
            idx=keys.index(table)
            assert fixture["data"][idx] is None
            fixture["data"][idx]=item["params"]+[item["reachable"]]
            zeroLF_results.append({"table":item["table"],"certificate":
                                   item["params"]+[item["reachable"]]})
        assert all(fixture["data"][keys.index(t)] is not None for t in zeroLF_keys)
    zeroRF_results=[]
    zeroRF_keys=set()
    haltRF="1RB0LA_1RC---_0RD1RF_0LD0RE_0RF1RC_1LF1RA"
    if p.zeroRF_search is not None:
        assert p.zeroLF_search is not None, "E0=0RF adapter builds on the accepted E0=0LF reduction"
        assert p.bound>=2635, "finite 0RF halt witness requires a weighted threshold >=2635"
        report=json.loads(p.zeroRF_search.read_text())
        assert report["kind"]=="untrusted candidate search, NOT formal Cover"
        assert report["target"]=="Raw36 D1=0RE E0=0RF"
        expected_zeroRF={
          "1RB0LA_1RC---_0RD0LA_0LD0RE_0RF1RA_1LF1LC",
          "1RB0LA_1RC---_0RD0LD_0LD0RE_0RF1RA_1LE1LF",
          "1RB0LA_1RC---_0RD1LA_0LD0RE_0RF1RA_1LE1LF",
          "1RB0LA_1RC---_0RD1RD_0LD0RE_0RF1RA_1LE1LF",
          "1RB1LD_1RC0LE_0RD---_0LD0RE_0RF1RA_1LF1LA",
          "1RB1LD_1RC1RB_0RD---_0LD0RE_0RF1RA_1LF1LA",
        }
        assert len(report["results"])==6 and report["found"] in (5,6)
        assert report["found"]==sum("params" in row for row in report["results"])
        assert {x["table"] for x in report["results"]}==expected_zeroRF
        zeroRF_keys={t for t in keys if t[24:27]=="0RF"}
        expected_zeroRF_keys={t.replace("_","") for t in expected_zeroRF}
        halt_key=haltRF.replace("_","")
        assert expected_zeroRF_keys<=zeroRF_keys and halt_key in zeroRF_keys
        missing_zeroRF={t for t in zeroRF_keys
                        if fixture["data"][keys.index(t)] is None}
        assert missing_zeroRF==expected_zeroRF_keys|{halt_key},missing_zeroRF
        for item in report["results"]:
            table=item["table"].replace("_","")
            assert table in expected_zeroRF_keys
            idx=keys.index(table)
            if item["table"]==HARD_RF:
                # Exact source proof for an arbitrary untouched left tail.
                # The archived automata search legitimately found only 5/6.
                fixture["data"][idx]=["h"]
                zeroRF_results.append({"table":item["table"],"certificate":["h"],
                    "theorem":"BB6.Agent29Raw36D110Hard11.never"})
                continue
            assert isinstance(item["params"],list) and item["params"]
            assert item["params"][0] in ("r","m","p")
            assert isinstance(item["reachable"],int) and item["reachable"]>0
            fixture["data"][idx]=item["params"]+[item["reachable"]]
            zeroRF_results.append({"table":item["table"],"certificate":
                                   item["params"]+[item["reachable"]]})
        # The seventh 0RF holdout is a finite-halting machine: 2,634 ordinary
        # transitions reach its unique undefined B1 slot.  Audit.last checks
        # this exact source query in Lean; the candidate simulator is not trusted.
        # Keys are symbol-major (A0..F0, then A1..F1), so B1 is chars 9:12.
        assert halt_key[9:12]=="---" and halt_key[24:27]=="0RF"
        fixture["data"][keys.index(halt_key)]=["l",2634,3]
        assert all(fixture["data"][keys.index(t)] is not None for t in zeroRF_keys)
    treefile=staging/"direct10-census.json"
    treefile.write_text(json.dumps(census,separators=(",",":"))+"\n")
    fixture_file=staging/"direct10-two-children.xz.b64"
    fixture_file.write_text(base64.b64encode(lzma.compress(
      json.dumps(fixture,separators=(",",":")).encode())).decode()+"\n")
    subprocess.run([sys.executable,str(HERE/"compose_accepted.py"),
       "--inputs",str(p.archives.resolve()),"--work",str(work),"--download"],
       check=True)
    predecessor=json.loads((work/"manifest.json").read_text())
    assert predecessor["claim"]["theorem"]=="BB6.Agent29Raw36.parent_cover_from_nine"

    # Compile Agent28's pinned fused-return theorem against its authenticated
    # original-source dependency closure before using it as an Audit.proven leaf.
    fused_meta = None
    if p.zeroRF_search is not None:
        p.archives.mkdir(parents=True, exist_ok=True)
        dep_zip = p.archives.resolve() / "raw36-counter2-lean-proof.zip"
        if not dep_zip.exists():
            with dep_zip.open("wb") as f:
                subprocess.run(["gh","api","repos/FlareZ123/bb6/actions/artifacts/15236094425/zip"],stdout=f,check=True)
        dep_sha = base.file_sha(dep_zip)
        assert dep_sha == "f44dc771c8d11189a074979c1ee2061e1b07d75946bc886dbe4fe3af7b0677d5"
        version = subprocess.check_output(["lean","--version"],text=True).strip()
        compiler = Path(subprocess.check_output(["lean","--print-prefix"],text=True).strip()) / "bin/lean"
        compiler_sha = base.file_sha(compiler)
        assert compiler_sha == "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
        with zipfile.ZipFile(dep_zip) as z:
            # The upload includes both /tmp/a28-raw36-counter2/ and a log
            # under /tmp, so GitHub stores the proof closure beneath the
            # common-root directory rather than at ZIP root.
            # Accept root or a single prefixed manifest and authenticate
            # every module against the same archive prefix.
            manifest_paths = [name for name in z.namelist()
                              if name.rsplit("/", 1)[-1] == "manifest.json"]
            assert len(manifest_paths) == 1, manifest_paths
            manifest_path = manifest_paths[0]
            assert not manifest_path.startswith("/") and ".." not in Path(manifest_path).parts
            archive_prefix = manifest_path[:-len("manifest.json")]
            dm = json.loads(z.read(manifest_path))
            assert dm["schema_version"] == 1 and dm["lean_version"] == version
            assert dm["lean_binary"]["sha256"] == compiler_sha
            assert "SweepPumping" in {e["module"] for e in dm["modules"]}
            for entry in dm["modules"]:
                rel = Path(*entry["module"].split("."))
                for ext,field in ((".lean","source_sha256"),(".olean","olean_sha256")):
                    member = archive_prefix + rel.with_suffix(ext).as_posix()
                    data = z.read(member)
                    assert base.sha(data) == entry[field], (entry["module"],ext)
                    dest = work / rel.with_suffix(ext)
                    dest.parent.mkdir(parents=True,exist_ok=True)
                    if dest.exists():
                        assert base.file_sha(dest) == entry[field], (entry["module"],ext)
                    else:
                        dest.write_bytes(data)
        fused_b64 = REPO / "im-results/agent28-raw36-d110-macro/fused-source.tar.xz.b64"
        archive = base64.b64decode(fused_b64.read_bytes())
        archive_sha = hashlib.sha256(archive).hexdigest()
        assert archive_sha == "dffbca97117dacf8a0f9727496352af6c181946984c20dd0b324f1938f42429a"
        fused_dir = work / "agent28-d110-fused"
        fused_dir.mkdir(parents=True,exist_ok=False)
        with tarfile.open(fileobj=io.BytesIO(archive),mode="r:xz") as tf:
            for member in tf.getmembers():
                target = (fused_dir/member.name).resolve()
                assert target == fused_dir.resolve() or fused_dir.resolve() in target.parents
            tf.extractall(fused_dir)
        build_script = next(fused_dir.rglob("build.sh"),None)
        assert build_script is not None
        build_root = build_script.parent
        build = subprocess.run(["bash","build.sh"],cwd=build_root,
            env=dict(os.environ,LEAN_PATH=str(work)),text=True,capture_output=True)
        build_log = build.stdout + build.stderr
        (work/"agent28-d110-fused-build.log").write_text(build_log)
        if build.returncode:
            print(build_log[-20000:],file=sys.stderr)
            raise RuntimeError("Agent28 fused D110 proof build failed")
        assert "sorryAx" not in build_log and "native_decide" not in build_log
        for ext in (".olean",".lean"):
            for source_path in build_root.rglob("*"+ext):
                rel = source_path.relative_to(build_root)
                dst = work/rel
                dst.parent.mkdir(parents=True,exist_ok=True)
                if dst.exists():
                    assert base.file_sha(dst) == base.file_sha(source_path), str(rel)
                else:
                    shutil.copy2(source_path,dst)
        fused_source = work/"Raw36D110Fused.lean"
        fused_olean = work/"Raw36D110Fused.olean"
        assert fused_source.is_file() and fused_olean.is_file()
        (work/"Raw36D110FusedAudit.lean").write_text(
            "import Raw36D110Fused\n#print axioms BB6.Agent28Macro.Raw36.never\n")
        fused_profile = check_axioms(run_lean(work,"Raw36D110FusedAudit"),
            ["BB6.Agent28Macro.Raw36.never"])
        fused_meta = {"source_archive_sha256":archive_sha,
            "dependency_artifact_id":15236094425,"dependency_artifact_zip_sha256":dep_sha,
            "dependency_workflow_run_id":dm["workflow"]["run_id"],
            "module_source_sha256":base.file_sha(fused_source),
            "module_olean_sha256":base.file_sha(fused_olean),"axioms":fused_profile}
    generator=HERE/"generate_direct10_multi.py"
    selected=[4,13]
    if p.zeroLF_search is not None: selected.append(5)
    if p.zeroRF_search is not None:
        selected.extend([11,23,12,16,17])
    selected_children=",".join(map(str,sorted(selected)))
    assert json.loads(treefile.read_text())["parent"] == census["parent"]
    subprocess.run([sys.executable,str(generator),str(treefile),str(work),
       str(fixture_file),"300","10",selected_children],check=True)
    run_lean(work,"Raw36D110Base")
    if p.zeroRF_search is not None:
        manual=HERE/"Raw36D110Hard11.lean"
        (work/manual.name).write_bytes(manual.read_bytes())
        checked=run_lean(work,manual.stem)
        check_axioms(checked,["BB6.Agent29Raw36D110Hard11.entry",
            "BB6.Agent29Raw36D110Hard11.pump","BB6.Agent29Raw36D110Hard11.never"])
    for name in sorted(x.stem for x in work.glob("Raw36D110Automata*.lean")):
        run_lean(work,name)
    for name in sorted(x.stem for x in work.glob("Raw36D110Sweep*.lean")):
        run_lean(work,name)
    kids=["04","13"]
    if p.zeroLF_search is not None: kids.append("05")
    if p.zeroRF_search is not None:
        kids.extend(["11","23","12","16","17"])
    for kid in sorted(kids):
        r=run_lean(work,"Raw36D110Kid"+kid)
        check_axioms(r,["BB6.Agent29Raw36D110.kid"+kid+"_bound"])
    # First-level 16 side-cycle Cover source already accepted independently.
    subprocess.run([sys.executable,str(HERE/"emit_direct10_eight.py"),
       "--census",str(p.census.resolve()),
       "--source",str(work/"Raw36D110Live8.lean"),
       "--summary",str(work/"direct10-source-16cycles.json"),
       "--bound",str(p.bound)],check=True)
    r=run_lean(work,"Raw36D110Live8")
    ns8="BB6.Agent29Raw36D110Live8."
    check_axioms(r,[ns8+x for x in ("parent_root","parent_nohalt",
        "parent_query","haltChild","ordinaryExact","liveComplete",
        "cycleCover","parent_cover_from_live8","live_count")])
    names=[
      ("Raw36D110Live7AfterE0LE","BB6.Agent29Raw36D110Live7.",(
        "child04_identity","child04_cover","live8_from_live7",
        "parent_cover_from_live7","live7_count")),
      ("Raw36D110Live6AfterE0LE1LB","BB6.Agent29Raw36D110Live6.",(
        "child13_identity","child13_cover","live7_from_live6",
        "parent_cover_from_live6","live6_count")),
    ]
    if p.zeroLF_search is not None:
        names.append(("Raw36D110Live5AfterE0LE1LB0LF","BB6.Agent29Raw36D110Live5.",(
            "child05_identity","child05_cover","live6_from_live5",
            "parent_cover_from_live5","live5_count")))
    if p.zeroRF_search is not None:
        names.append(("Raw36D110Live4AfterE0LE1LB0LF0RF","BB6.Agent29Raw36D110Live4.",(
            "child11_identity","child11_cover","live5_from_live4",
            "parent_cover_from_live4","live4_count")))
        names.append(("Raw36D110Live3AfterE0LE1LB0LF0RF1RF","BB6.Agent29Raw36D110Live3.",(
            "child23_identity","child23_cover","live4_from_live3",
            "parent_cover_from_live3","live3_count")))
        names.append(("Raw36D110Live0AfterE0LE1LB0LF0RF1RF1LA1LE1LF","BB6.Agent29Raw36D110Live0.",(
            "child12_identity","child12_cover","child16_identity","child16_cover",
            "child17_identity","child17_cover","live3_from_live0",
            "parent_cover_from_live0","live0_count")))
    profiles={}
    for name,ns,required in names:
        file=HERE/(name+".lean")
        (work/file.name).write_bytes(file.read_bytes())
        compiled=run_lean(work,name)
        profiles.update(check_axioms(compiled,[ns+x for x in required]))
    last=work/(names[-1][0]+".olean")
    include_zeroLF=p.zeroLF_search is not None
    include_zeroRF=p.zeroRF_search is not None
    include_oneRF=include_zeroRF
    oneRF_keys={t for t in keys if t[24:27]=="1RF"} if include_oneRF else set()
    oneLA_keys={t for t in keys if t[24:27]=="1LA"} if include_oneRF else set()
    oneLE_keys={t for t in keys if t[24:27]=="1LE"} if include_oneRF else set()
    oneLF_keys={t for t in keys if t[24:27]=="1LF"} if include_oneRF else set()
    closed=["0LE","1LB"]+ (["0LF"] if include_zeroLF else []) + (["0RF"] if include_zeroRF else []) + (["1RF","1LA","1LE","1LF"] if include_oneRF else [])
    all_live=["0LF","0RF","1LA","1LB","1LE","1LF","1RF"]
    remaining=[x for x in all_live if x not in closed]
    parent_theorem=("BB6.Agent29Raw36D110Live0.parent_cover_from_live0" if include_oneRF
                    else "BB6.Agent29Raw36D110Live3.parent_cover_from_live3" if include_zeroRF
                    else "BB6.Agent29Raw36D110Live5.parent_cover_from_live5" if include_zeroLF
                    else "BB6.Agent29Raw36D110Live6.parent_cover_from_live6")
    receipt={
      "status":"original-source accepted D110 whole-child Covers with "
               +str(len(remaining))+" live E0 obligations",
      "source_revision":subprocess.check_output(["git","rev-parse","HEAD"],
                                     cwd=REPO,text=True).strip(),
      "parent":"1RB---_1RC---_0RD---_0LD0RE_------_------",
      "B":p.bound,
      "E0_children_closed":closed,
      "E0_ordinary_cycle_children_closed":16,
      "remaining_E0_cover_count":len(remaining),
      "remaining_E0_moves":remaining,
      "whole_E0_0LE_child_proof":"BB6.Agent29Raw36D110Live7.child04_cover",
      "whole_E0_1LB_child_proof":"BB6.Agent29Raw36D110Live6.child13_cover",
      "whole_E0_0LF_child_proof":("BB6.Agent29Raw36D110Live5.child05_cover" if include_zeroLF else None),
      "whole_E0_0RF_child_proof":("BB6.Agent29Raw36D110Live4.child11_cover" if include_zeroRF else None),
      "whole_E0_1RF_child_proof":("BB6.Agent29Raw36D110Live3.child23_cover" if include_oneRF else None),
      "whole_E0_1LA_child_proof":("BB6.Agent29Raw36D110Live0.child12_cover" if include_oneRF else None),
      "whole_E0_1LE_child_proof":("BB6.Agent29Raw36D110Live0.child16_cover" if include_oneRF else None),
      "whole_E0_1LF_child_proof":("BB6.Agent29Raw36D110Live0.child17_cover" if include_oneRF else None),
      "parent_theorem":parent_theorem,
      "one_new_machine":LITERAL,"new_machine_certificate":["r",6,9,5,1318],
      "candidate_0LE":{"original_open":13,"far":12,"structured":1},
      "candidate_1LB":{"original_open":len(keys13),"far":far13,"structured":structured13,"new_r":1},
      "candidate_0LF":({"source_open_tables":len(zeroLF_keys),
                        "previously_certified":len(zeroLF_keys)-len(zeroLF_results),
                        "new_nonhalting":len(zeroLF_results),
                        "certificates":zeroLF_results} if include_zeroLF else None),
      "candidate_0RF":({"source_open_tables":len(zeroRF_keys),
                        "previously_certified":len(zeroRF_keys)-len(zeroRF_results)-1,
                        "new_nonhalting":len(zeroRF_results),
                        "halting_literal":haltRF,
                        "halting_ordinary_steps":2634,
                        "halting_slot_index":3,
                        "certificates":zeroRF_results} if include_zeroRF else None),
      "candidate_1LA":({"source_open_tables":len(oneLA_keys)} if include_oneRF else None),
      "candidate_1LE":({"source_open_tables":len(oneLE_keys)} if include_oneRF else None),
      "candidate_1LF":({"source_open_tables":len(oneLF_keys)} if include_oneRF else None),
      "candidate_1RF":({"source_open_tables":len(oneRF_keys),
                        "fused_literal":"1RB0LF_1RC0RB_0RD0RA_0LD0RE_1RF---_1LA0LF",
                        "theorem":"BB6.Agent28Macro.Raw36.never",
                        "source_archive_sha256":fused_meta["source_archive_sha256"],
                        "dependency_artifact_id":fused_meta["dependency_artifact_id"],
                        "dependency_artifact_zip_sha256":fused_meta["dependency_artifact_zip_sha256"],
                        "module_source_sha256":fused_meta["module_source_sha256"],
                        "module_olean_sha256":fused_meta["module_olean_sha256"],
                        "axioms":fused_meta["axioms"]} if include_oneRF else None),
      "predecessor_source":predecessor["claim"],
      "root_olean_sha256":base.file_sha(last),
      "source_sha256":base.file_sha(HERE/(names[-1][0]+".lean")),
      "axioms":profiles,
    }
    outname=("raw36-d110-e0le-1lb-0lf-0rf-1rf-1la-1le-1lf-accepted.json" if include_oneRF
             else "raw36-d110-e0le-1lb-0lf-0rf-accepted.json" if include_zeroRF
             else "raw36-d110-e0le-1lb-0lf-accepted.json" if include_zeroLF
             else "raw36-d110-e0le-and-1lb-accepted.json")
    (work/outname).write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    print("PASS: all "+str(len(child04)+len(keys13)+len(zeroLF_keys)+len(zeroRF_keys)+len(oneRF_keys)+len(oneLA_keys)+len(oneLE_keys)+len(oneLF_keys))
          +" literal OPEN descendants in selected E0 branches Lean checked; "
          +str(len(closed))+" whole E0 children closed, "+str(len(remaining))
          +" conditional E0 Covers left",flush=True)
if __name__=="__main__":main()
