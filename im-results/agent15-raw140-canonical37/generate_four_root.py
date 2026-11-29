"""Replay the exact four-hole search and generate source-level Lean Covers.

Run from repository root. --pilot checks a 25-root subset (14 FAR-only,
11 with one block witness each); --all checks all 109 candidate roots.
--ids accepts a comma-separated subset of the 109. --late covers two further
roots at bound 25000 using exact late last-hole queries. --seeded additionally
uses the three reached-seed witnesses to cover two more roots. Only the generated
kernel proofs establish Covers; the manifest and search are untrusted.
"""
import argparse
import base64
import concurrent.futures as cf
import hashlib
import json
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import zlib

DIR = Path(__file__).resolve().parent
UP = DIR.parent / "agent10-nov26-cryptids"
sys.path[:0] = [str(UP), str(DIR.parent / "agent13-block-far")]
import generate_raw140_deep as core
from generate_multi import generate

NS = "BB6.Agent15Raw140FourRoot"
BLOCK_NS = "BB6.Agent15Raw140FourBlocks"
PILOT = [416,634,628,635,624,631,193,148,143,152,151,259,305,149,
         417,357,360,630,633,146,150,197,196,636,195]
MANIFEST_HASH = "95c448009ddc4dfda30058a96db17b8d0000f394e8c0283783da0530814928ca"

def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()

def noimports(s):
    return "\n".join(l for l in s.splitlines() if not l.startswith("import "))+"\n"

def block_module(i, t, args, tmp):
    width,cap,mod,runs,flip,mode = args
    name = f"A15FourBlock{i:05}"
    generate(t,tmp,width=width,cap=cap,mod=mod,runs=runs,flip=flip,
             name=name,left_mode=mode,minimize_left=True)
    ns = ("BB6BlockFAR2." if width==2 else "BB6BlockFAR.")+name
    codes = [24 if a=="---" else 4*(ord(a[2])-65)+2*int(a[0])+int(a[1]=="R")
             for a in core.parse(t)]
    reflected = "FAR.reflectPartial p" if flip else "p"
    proof = f"BB6BlockFAR.transfer_never {ns}.machine"
    if flip:
        result = f"""  apply FAR.reflectNever m
  apply {proof} (reflectTable m)
  · rw [table_eq]
    exact FAR.reflectCompatible p m hm
  · exact {ns}.never"""
    else:
        result = f"""  apply {proof} m
  · rwa [table_eq]
  · exact {ns}.never"""
    wrapper = f"""
namespace {BLOCK_NS}.B{i}
open BB6Coverage BB6.Agent31ThreeHole
def p : PartialMachine := FAR.fromCodes {codes}
theorem table_eq : BB6BlockFAR.partialTable {ns}.machine = {reflected} :=
  tableOK_sound _ _ (by decide)
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
{result}
#print axioms never
end {BLOCK_NS}.B{i}
"""
    return noimports((tmp/(name+"Packed.lean")).read_text()) + noimports((tmp/(name+"Proof.lean")).read_text()) + wrapper

def main():
    p = argparse.ArgumentParser()
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument("--pilot",action="store_true")
    g.add_argument("--all",action="store_true")
    g.add_argument("--ids")
    g.add_argument("--late",action="store_true")
    g.add_argument("--seeded",action="store_true")
    args=p.parse_args()
    raw=zlib.decompress(base64.b64decode((DIR/"four-root-witnesses.json.zlib.b64").read_text()))
    assert hashlib.sha256(raw).hexdigest()==MANIFEST_HASH
    w=json.loads(raw)
    roster=json.loads((UP/"raw140-residuals.json").read_text())["residuals"]
    roots=[(i,t) for i,t in enumerate(roster) if t.count("---")==4]
    assert len(roster)==814 and len(roots)==115
    with tempfile.TemporaryDirectory() as temp:
        tmp=Path(temp)
        sp.run(["g++","-O3","-std=c++20","im-results/agent7-raw49/cut.cpp","-o",str(tmp/"cut")],check=True)
        sp.run(["g++","-O3","-std=c++20","im-results/agent19-raw40-cut/farbank.cpp","-o",str(tmp/"farbank")],check=True)
        def scan(row):
            i,t=row
            path=tmp/str(i)
            sp.run([str(tmp/"cut"),t,"10000","32","4",str(path)],check=True,stdout=sp.DEVNULL)
            return i,t,json.loads(path.with_suffix(".json").read_text()),path.with_suffix(".open").read_text().splitlines()
        with cf.ThreadPoolExecutor(max_workers=4) as pool:
            rows=list(pool.map(scan,roots))
        opens=sorted({o for _,_,_,os in rows for o in os})
        assert len(opens)==15294 and digest("".join(f"{i} {t}\n" for i,t in enumerate(opens)))==w["roster_hash"]
        seeds=tmp/"seeds"
        seeds.write_text("\n".join(w["seeds"])+"\n")
        def bank(part):
            payload="".join(f"{i} {t.replace('_','')}\n" for i,t in part)
            result=sp.run([str(tmp/"farbank"),"5",str(seeds)],input=payload,text=True,capture_output=True,check=True)
            return {int(i):c for i,c in (l.split() for l in result.stdout.splitlines())}
        allrows=list(enumerate(opens))
        with cf.ThreadPoolExecutor(max_workers=3) as pool:
            found=dict(x for part in pool.map(bank,[allrows[k::3] for k in range(3)]) for x in part.items())
        assert len(found)==13531 and digest("".join(f"{i} {found[i]}\n" for i in sorted(found)))==w["far_hash"]
        blockargs={i:ps for ps,ids in w["block_groups"] for i in ids}
        assert len(blockargs)==1754 and not set(found)&set(blockargs)
        far={opens[i]:c for i,c in found.items()}
        blocks={opens[i]:i for i in blockargs}
        index={t:i for i,t in enumerate(opens)}
        closed=[(i,t,tree,os) for i,t,tree,os in rows if all(o in far or o in blocks for o in os)]
        pending={str(i):sorted({index[o] for o in os if o not in far and o not in blocks}) for i,t,tree,os in rows if any(o not in far and o not in blocks for o in os)}
        assert [i for i,*_ in closed]==w["closed"] and pending==w["pending"]
        bound=25000 if args.late or args.seeded else 10000
        seeded_ids={7396,8283,6515} if args.seeded else set()
        late_ids={6956:(20142,5),6959:(11694,5),6962:(11706,5),11386:(11065,7)}
        if args.late or args.seeded:
            def strengthen(tree):
                if tree[0]=="open" and index[tree[1]] in late_ids:
                    return ["last",*late_ids[index[tree[1]]]]
                if tree[0]=="split":
                    return [*tree[:3],[strengthen(c) for c in tree[3]]]
                return tree
            blocks.update({opens[i]:i for i in seeded_ids})
            wanted={497,729}|({414,495} if args.seeded else set())
            selected=[]
            for i,t,tree,os in rows:
                if i not in wanted: continue
                reduced=[o for o in os if index[o] not in late_ids]
                assert all(o in far or o in blocks for o in reduced)
                selected.append((i,t,strengthen(tree),reduced))
            assert {r[0] for r in selected}==wanted
        else:
            wanted=set(PILOT if args.pilot else w["closed"] if args.all else map(int,args.ids.split(",")))
            assert wanted <= set(w["closed"]) and wanted
            selected=[r for r in closed if r[0] in wanted]
        core.BOUND=bound
        needed=sorted({blocks[o] for _,_,_,os in selected for o in os if o in blocks and blocks[o] not in seeded_ids})
        modules={}
        if seeded_ids:
            sp.run([sys.executable,str(DIR/"generate_seeded_leaves.py")],check=True)
            name="Raw140FourSeededBridge"
            body="import Raw140SeededLeaves\n"
            for i in sorted(seeded_ids):
                src=f"BB6.Agent15Raw140SeededLeaves.L{i}"
                body+=f"""
namespace {BLOCK_NS}.B{i}
abbrev p := {src}.p
theorem never := {src}.never
end {BLOCK_NS}.B{i}
"""
            (DIR/(name+".lean")).write_text(body)
            modules.update({i:name for i in seeded_ids})
        for start in range(0,len(needed),12):
            ids=needed[start:start+12]
            name=f"Raw140FourBlockGroup{start//12:03}"
            header="import BlockFAR\nimport BlockFAR2\nimport RangeCheck\nimport RangeCheck2\nimport ZipThreeHoleAudit\nimport BlockFARBridge\n"
            body=header+"\n".join(block_module(i,opens[i],blockargs[i],tmp) for i in ids)
            (DIR/(name+".lean")).write_text(body)
            modules.update({i:name for i in ids})
        names=[]
        for i,t,tree,os in selected:
            name=f"Raw140FourRoot{i:03}"
            names.append(name)
            imports="".join(f"import {n}\n" for n in sorted({modules[blocks[o]] for o in os if o in blocks}))
            body=(core.HEADER+core.theorem(i,t,tree,far,blocks)+"\nend BB6.Agent10Raw140Deep\n").replace("BB6.Agent10Raw140Deep",NS).replace("BB6.Agent10Raw140Block",BLOCK_NS)
            (DIR/(name+".lean")).write_text(imports+body)
        body="".join(f"import {n}\n" for n in names)+f"""
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NS}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
structure Closed where
  table : PartialMachine
  safe : Cover (WeightedBound {bound}) table
def closed : List Closed := [
"""+",\n".join(f"  ⟨R{i}.p, R{i}.cover⟩" for i,*_ in selected)+f"""
]
theorem closed_count : closed.length = {len(selected)} := by decide
theorem matches_sound (p : PartialMachine)
    (h : closed.any (fun c => tableOK p c.table) = true) :
    Cover (WeightedBound {bound}) p := by
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
  have he := tableOK_sound p c.table hc
  rw [he]
  exact c.safe
#print axioms closed_count
#print axioms matches_sound
end {NS}
"""
        (DIR/"Raw140FourRootCovers.lean").write_text(body)
        # Reuse the accepted exact root-consumer proof, changing only its
        # roster and expected count. No arithmetic-only union claim.
        consumer=(DIR/"Raw140RootThreeLocal.lean").read_text()
        consumer=consumer.replace("Raw140ThreeRootCovers","Raw140FourRootCovers").replace("Agent15Raw140ThreeRootCut","Agent15Raw140FourRootCut").replace("Agent15Raw140ThreeRoot","Agent15Raw140FourRoot").replace("matchesThree","matchesFour").replace("three-hole","four-hole").replace("remaining.length = 770",f"remaining.length = {814-len(selected)}")
        if bound!=10000:
            consumer=consumer.replace("10000",str(bound)).replace("exact Or.inl hb","exact Or.inl (fun k d hk hd => Nat.le_trans (hb k d hk hd) (by decide))")
        (DIR/"Raw140RootFourLocal.lean").write_text(consumer)
        summary={"bound":bound,"root_count":115,"opens":len(opens),"far":len(far),"block":len(blocks),"candidate_roots":w["closed"],"selected_roots":sorted(wanted),"block_witnesses_emitted":len(needed),"pending":{i:[{"id":j,"table":opens[j]} for j in ids] for i,ids in pending.items()}}
        (DIR/"raw140-four-root-summary.json").write_text(json.dumps(summary,indent=2)+"\n")
        print(f"emitted {len(selected)} root proofs at {bound} and {len(needed)} block proofs",flush=True)

if __name__=="__main__":
    main()
