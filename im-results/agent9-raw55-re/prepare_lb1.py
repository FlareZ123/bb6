#!/usr/bin/env python3
"""Replay frozen exact LB1 or OLF subparent discoveries; no new search."""
import json, subprocess, sys, tempfile
from pathlib import Path
root=Path(__file__).resolve().parent
batch=Path(sys.argv[1]).stem

# The six later discovery runs are already finished. Recover the exact tags
# from their frozen artifact filenames rather than rerunning candidate search.
def auto_batch(ids):
    is_olf=batch.startswith("Raw55OLFBatch") or batch=="Raw55OLF1RAFinal"
    is_rd=batch=="Raw55ZeroRDFull"
    is_re=batch.startswith("Raw55RE1Batch")
    is_x=batch.startswith("Raw55XBatch")
    is_z=batch in ("Raw55ZeroRCFull","Raw55Z1LFFinal")
    roster=(root.parent/"agent25-raw55/Raw55-open.txt").read_text().splitlines()
    swept="1RB---_1RC---_0RD0RC_1LD0RE_---1LB_------"
    previous=(set(json.loads((root.parent/"agent25-raw55/olf_subparents.json").read_text())) if is_olf else {tag for tag,_ in json.loads((root/"lb1_discovery_runs.json").read_text())["Raw55LB1BatchA"]})
    complete={}
    seen=set()
    if is_z or is_rd or is_re or is_x:
        previous=set()
    if batch=="Raw55ZeroRCFull":
        for tag,spec in sorted(json.loads((root/"zero_rc_subparents.json").read_text()).items()):
            c=spec["c1"]
            parent=f"1RB---_1RC---_0RD{c}_1LD0RE_---0RC_------"
            assert tag=="Z"+c and spec["parent"]==parent and roster.count(parent)==1 and spec["bound"]==7014
            assert spec["counts"]["open"]==spec["far"]+sum(len(spec.get(k,[])) for k in ("ngrams","recipes","counters","late","lateCycles","bidfa"))
            subprocess.run([sys.executable,str(root/"generate_siblings.py"),tag],check=True)
            complete[tag]=parent
            seen.add(tag)
    with tempfile.TemporaryDirectory(prefix="raw55-lb1-b-") as tmp:
        for rid in ids:
            d=Path(tmp)/str(rid)
            subprocess.run(["gh","run","download",str(rid),"--repo","FlareZ123/bb6","--name","raw55-lf-discovery","--dir",str(d)],check=True)
            bank=list(d.rglob("z*_discovery.json" if is_z else "rd0e*_discovery.json" if is_rd else "re1e*_discovery.json" if is_re else "olf*_discovery.json" if is_olf else "x*_discovery.json" if is_x else "lb1c*_discovery.json"))
            assert len(bank)==1,(rid,bank)
            spec=json.loads(bank[0].read_text())
            if is_x:
                e,i,mv=spec["move"],spec["extra_slot"],spec["extra_move"]
                assert i=={"0LE":8,"1LE":8,"1RA":1,"1RF":11}[e]
                cells=["1RB","---","1RC","---","0RD","---","1LD","0RE","---",e,"---","---"]
                assert cells[i]=="---"
                cells[i]=mv
                parent="_".join(cells[k]+cells[k+1] for k in range(0,12,2))
                tag=f"X{e}_{i}_{mv}"
            elif is_rd:
                c=spec["e0"]
                tag="RD0E"+c
                parent=f"1RB---_1RC---_0RD---_1LD0RE_{c}0RD_------"
            elif is_re:
                c=spec["e0"]
                tag="RE1E"+c
                parent=f"1RB---_1RC---_0RD---_1LD0RE_{c}1RE_------"
            elif is_olf:
                c=spec["f0"]
                tag="OLF"+c
                parent=f"1RB---_1RC---_0RD---_1LD0RE_---0LF_{c}---"
            elif is_z:
                c=spec["c1"]
                tag="Z"+c
                parent=f"1RB---_1RC---_0RD{c}_1LD0RE_---0RC_------"
            else:
                c=spec["c1"]
                tag="LB1C"+c
                parent=f"1RB---_1RC---_0RD{c}_1LD0RE_---1LB_------"
            assert bank[0].name==tag.lower()+"_discovery.json"
            assert tag not in seen and tag not in previous and parent!=swept
            assert spec["move"]==("0RC" if is_z else "0RD" if is_rd else "1RE" if is_re else "0LF" if is_olf else e if is_x else "1LB") and spec["parent"]==parent and roster.count(parent)==1
            assert spec["bound"]==55000
            seen.add(tag)
            missing=spec.pop("missing",[])
            if batch=="Raw55XBatchP":
                assert tag=="X1LE_8_1LB" and rid==47869728602
                literal="1RB1RF1RC0LB0RD1RA1LD0RE1LB1LE---0RC"
                assert missing==[[102,literal]] and "102" not in spec["counters"]
                spec["counters"]["102"]=[literal,"M102"]
                missing=[]
            if batch=="Raw55XBatchK":
                assert tag=="X0LE_8_0LA" and rid==47760452675
                expected=[[1316,"1RB1LE1RC0RE0RD0RF1LD0RE0LA0LE1RA---"],[1325,"1RB1LE1RC1RF0RD0RF1LD0RE0LA0LE1RA---"],[1333,"1RB1LE1RC---0RD0RF1LD0RE0LA0LE1RF0RB"],[1396,"1RB1LE1RC0RB0RD1RF1LD0RE0LA0LE0RA---"]]
                assert sorted(missing)==expected, missing
                for i,literal in expected:
                    assert str(i) not in spec["counters"]
                    spec["counters"][str(i)]=[literal,f"M{i}"]
                missing=[]
            if batch=="Raw55XBatchJ":
                assert tag=="X0LE_8_0LF" and rid==47760474122
                expected=[[622,"1RB---1RC0RB0RD0RA1LD0RE0LF0LE1LA1LE"],[627,"1RB---1RC0LD0RD0RA1LD0RE0LF0LE1LB1LE"],[721,"1RB---1RC1RF0RD0RB1LD0RE0LF0LE1RA1LE"],[1114,"1RB1LF1RC0RB0RD---1LD0RE0LF0LE1LA1RD"]]
                assert sorted(missing)==expected, missing
                for i,literal in expected:
                    assert str(i) not in spec["counters"]
                    spec["counters"][str(i)]=[literal,f"M{i}"]
                missing=[]
            if batch=="Raw55XBatchI":
                assert tag=="X0LE_8_1LF" and rid==47760521124
                literal="1RB1LA1RC1RF0RD---1LD0RE1LF0LE0RA0LE"
                assert missing==[[331,literal]] and "331" not in spec["counters"]
                spec["counters"]["331"]=[literal,"M331"]
                missing=[]
            if batch=="Raw55XBatchE":
                assert tag=="X1RA_1_1RF" and rid==47758910101
                literal="1RB1RF1RC0LC0RD1LF1LD0RE---1RA1LC1RB"
                assert missing==[[300,literal]] and "300" not in spec["counters"]
                spec["counters"]["300"]=[literal,"M300"]
                missing=[]
            if batch=="Raw55XBatchB":
                assert tag=="X1RA_1_0LF" and rid==47720190658
                literal="1RB0LF1RC0RE0RD---1LD0RE1RD1RA1LE1LF"
                assert missing==[[372,literal]] and "372" not in spec["counters"]
                spec["counters"]["372"]=[literal,"M372"]
                missing=[]
            if batch=="Raw55Z1LFFinal":
                assert tag=="Z1LF" and rid==46849265353
                literal="1RB---1RC1LF0RD1LF1LD0RE0LF0RC1LA0LB"
                assert missing==[[168,literal]] and "168" not in spec["counters"]
                spec["counters"]["168"]=[literal,"Counter168"]
                missing=[]
            if batch=="Raw55OLFBatch0LAFinal":
                assert tag=="OLF0LA" and rid==47421433013
                expected=[[1660,"1RB1LB1RC1LD0RD1RE1LD0RE0RC0LF0LA---"],[2133,"1RB1LF1RC---0RD0RA1LD0RE1RD0LF0LA0LE"],[2135,"1RB1LF1RC---0RD0RA1LD0RE1RD0LF0LA0LF"]]
                assert sorted(missing)==expected, missing
                for i,literal in expected:
                    assert str(i) not in spec["counters"]
                    spec["counters"][str(i)]=[literal,f"M{i}"]
                missing=[]
            if batch=="Raw55OLFBatch1LBFinal":
                assert tag=="OLF1LB" and rid==47421459901
                literal="1RB1RE1RC0LA0RD0RA1LD0RE0LB0LF1LB---"
                assert missing==[[14,literal]] and "14" not in spec["counters"]
                spec["counters"]["14"]=[literal,"Packet14"]
                missing=[]
            if batch=="Raw55OLFBatch1LEFinal":
                assert tag=="OLF1LE" and rid==47421468835
                expected=[[434,"1RB---1RC0RE0RD1RA1LD0RE0LA0LF1LE1LB"],[847,"1RB1LA1RC1RE0RD---1LD0RE0RA0LF1LE0LF"],[990,"1RB---1RC1RB0RD1RA1LD0RE0RB0LF1LE0LF"]]
                assert sorted(missing)==expected
                for i,literal in expected:
                    assert str(i) not in spec["counters"]
                    spec["counters"][str(i)]=[literal,f"M{i}"]
                spec["bound"]=84192029983184729
                missing=[]
            if batch=="Raw55OLF1RAFinal":
                assert tag=="OLF1RA" and rid==46846668610
                literal="1RB0LE1RC1LF0RD---1LD0RE1RD0LF1RA0LB"
                assert missing==[[874,literal]] and "874" not in spec["counters"]
                spec["counters"]["874"]=[literal,"Growth874"]
                missing=[]
            if batch=="Raw55RE1BatchD":
                assert tag=="RE1E1LF" and rid==47223840423
                expected=[[1050,"1RB0LA1RC---0RD1LC1LD0RE1LF1RE1RA0LF"],[1051,"1RB0LF1RC---0RD1LC1LD0RE1LF1RE1RA0LF"],[1052,"1RB0RF1RC---0RD1LC1LD0RE1LF1RE1RA0LF"],[1054,"1RB1RA1RC---0RD1LC1LD0RE1LF1RE1RA0LF"],[1055,"1RB1RB1RC---0RD1LC1LD0RE1LF1RE1RA0LF"],[1057,"1RB1RF1RC---0RD1LC1LD0RE1LF1RE1RA0LF"]]
                assert sorted(missing)==expected
                for i,literal in expected:
                    assert str(i) not in spec["counters"]
                    spec["counters"][str(i)]=[literal,f"M{i}"]
                missing=[]
            if batch=="Raw55RE1BatchC":
                assert tag=="RE1E1LB" and rid==47223825104
                literal="1RB---1RC0LF0RD0RA1LD0RE1LB1RE0LE0LF"
                assert missing==[[314,literal]] and "314" not in spec["counters"]
                spec["counters"]["314"]=[literal,"Counter314"]
                missing=[]
            if missing:
                print("INCOMPLETE",tag,rid,json.dumps(missing),flush=True)
                continue
            assert spec["counts"]["open"]==spec["far"]+sum(len(spec[k]) for k in ("ngrams","recipes","counters","late","lateCycles","bidfa"))
            dest=root/(tag.lower()+"_complete.json")
            dest.write_text(json.dumps(spec,sort_keys=True,separators=(",",":"))+"\n")
            print("FROZEN_BANK",tag,rid,dest.read_text().strip(),flush=True)
            subprocess.run([sys.executable,str(root/"generate_siblings.py"),tag],check=True)
            complete[tag]=parent
    assert complete,"No complete new bank; do not claim a union"
    if is_x:
        assert set(complete)==seen, (complete,seen)
    if is_rd:
        assert set(complete)=={"RD0E"+c for c in ("0LF","0RF","1LA","1LB","1LF","1RF")}
    tags=sorted(complete)
    branch_bound = 84192029983184729 if batch=="Raw55OLFBatch1LEFinal" else 55000
    lines=["import Raw55"+tag+"Data" for tag in tags]
    lines += ["set_option maxRecDepth 100000","set_option maxHeartbeats 0",
              "namespace BB6.Agent9"+batch,
              "open BB6Coverage BB6.Agent13BlankDelay BB6.Agent19CanonicalPartial BB6.Agent47CanonicalFrontier BB6.Agent50TNFPilot",
              "open BB6.Agent25Raw55Progress (equalTable equalTable_sound)"]
    for i,tag in enumerate(tags):
        literal=complete[tag].replace("_","")
        lines += [f"def expected{i} : PartialMachine := fun s =>","  match s.1.val,s.2 with"]
        for j in range(12):
            m=literal[3*j:3*j+3]
            if m!="---":
                v="⟨"+",".join((str(m[0]=="1").lower(),str(m[1]=="R").lower(),str(ord(m[2])-65)))+"⟩"
                lines.append(f"  | {j//2},{str(bool(j%2)).lower()} => some (some {v})")
        lines.append("  | _,_ => none")
        a="BB6.Agent9Raw55"+tag+"Audit"
        p=a+"."+tag.lower()+"Parent"
        lines += [f"theorem literal{i} : equalTable expected{i} {p} = true := by decide",
                  f"theorem cover{i} (p : PartialMachine) (h : equalTable p expected{i} = true)",
                  "    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 55000 m := by",
                  "  have he := equalTable_sound h",
                  f"  have ht := equalTable_sound literal{i}",
                  "  rw [he,ht] at hm",
                  f"  have hb := quotientSafe {p}_root {a}.all_branch m hm",
                  "  intro k d hk hd",
                  "  exact Nat.le_trans (hb k d hk hd) (by decide)"]
    lines += ["def selected (p : PartialMachine) : Bool :=",
              "  "+" || ".join(f"equalTable p expected{i}" for i in range(len(tags))),
              "theorem selected_sound (p : PartialMachine) (h : selected p = true)",
              "    (m : Machine) (hm : TNFQuotientCompatible p m) : WeightedBound 55000 m := by",
              "  simp only [selected, Bool.or_eq_true] at h"]
    pattern="h"
    for _ in tags[1:]:
        pattern="("+pattern+" | h)"
    if len(tags)>1:
        lines.append("  rcases h with "+pattern)
        lines += [f"  · exact cover{i} p h m hm" for i in range(len(tags))]
    else:
        lines.append("  exact cover0 p h m hm")
    lines += ["def remaining := BB6.Agent25Raw55Progress.remaining.filter (fun e => !selected e.2)",
              f"theorem removed_count : (BB6.Agent25Raw55Progress.remaining.filter (fun e => selected e.2)).length = {len(tags)} := by decide",
              f"theorem remaining_count : remaining.length = {271-len(tags)} := by decide",
              "theorem refined (m : Machine) (hm : TNFQuotientCompatible BB6.Agent25Raw55Cut.parent m) :",
              "    WeightedBound 55000 m ∨ ∃ e ∈ remaining, TNFQuotientCompatible e.2 m := by",
              "  rcases BB6.Agent25Raw55Progress.refined m hm with h | ⟨e,he,hq⟩",
              "  · exact Or.inl (by intro k d hk hd; exact Nat.le_trans (h k d hk hd) (by decide))",
              "  · cases hh : selected e.2 with",
              "    | false => exact Or.inr ⟨e,List.mem_filter.mpr ⟨he,by simp [hh]⟩,hq⟩",
              "    | true => exact Or.inl (selected_sound e.2 hh m hq)"]
    lines += [f"#print axioms literal{i}" for i in range(len(tags))]
    lines += ["#print axioms selected_sound","#print axioms removed_count","#print axioms remaining_count","#print axioms refined","end BB6.Agent9"+batch]
    (root/(batch+"Generated.lean")).write_text("\n".join(lines).replace("WeightedBound 55000",f"WeightedBound {branch_bound}")+"\n")
    print("UNION",len(tags),271-len(tags),",".join(tags),flush=True)

if batch.startswith(("Raw55RE1Batch","Raw55OLFBatch","Raw55XBatch")) or batch in ("Raw55LB1BatchB","Raw55LB1BatchC","Raw55LB1BatchD","Raw55OLFBatchNew","Raw55OLF1RAFinal","Raw55ZeroRCFull","Raw55Z1LFFinal","Raw55ZeroRDFull"):
    auto_batch(json.loads((root/"lb1_discovery_runs.json").read_text())[batch])
    sys.exit(0)

groups=json.loads((root/"lb1_discovery_runs.json").read_text())[batch]
with tempfile.TemporaryDirectory(prefix="raw55-lb1-banks-") as tmp:
    for tag,run_id in groups:
        c=tag[4:]
        parent=f"1RB---_1RC---_0RD{c}_1LD0RE_---1LB_------"
        assert parent in (root.parent/"agent25-raw55/Raw55-open.txt").read_text().splitlines()
        dest=root/(tag.lower()+"_complete.json")
        if dest.exists():
            spec=json.loads(dest.read_text())
        else:
            d=Path(tmp)/tag
            subprocess.run(["gh","run","download",str(run_id),"--repo","FlareZ123/bb6","--name","raw55-lf-discovery","--dir",str(d)],check=True)
            spec=json.loads((d/(tag.lower()+"_discovery.json")).read_text())
        assert spec["move"]=="1LB" and spec["c1"]==c and spec["parent"]==parent
        assert not spec.pop("missing",[]), tag
        assert spec["counts"]["open"]==spec["far"]+sum(len(spec[k]) for k in ("ngrams","recipes","counters","late","lateCycles","bidfa"))
        dest.write_text(json.dumps(spec,sort_keys=True,separators=(",",":"))+"\n")
        print("COMPLETE",tag,spec["counts"]["open"],spec["openSha"],flush=True)
        if dest.stat().st_size<12000:
            print("FROZEN_BANK",tag,dest.read_text().strip(),flush=True)
        subprocess.run([sys.executable,str(root/"generate_siblings.py"),tag],check=True)
