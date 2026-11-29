"""Generate complete weighted Covers for three-hole leaves of the nine-hole Raw140 cut.

Reuses the original exact cut/FAR candidate generators and Lean audit checker.
Search output is untrusted until the generated source is kernel checked.
Run from the repository root: python im-results/agent15-raw140-canonical37/generate_three_root.py
"""
import concurrent.futures as cf
import json
import hashlib
from pathlib import Path
import subprocess as sp
import sys
import tempfile

DIR = Path(__file__).resolve().parent
UP = DIR.parent / "agent10-nov26-cryptids"
sys.path.insert(0, str(UP))
import generate_raw140_deep as core

NS = "BB6.Agent15Raw140ThreeRoot"
ENHANCED = "--enhanced" in sys.argv
PREFIX = "Raw140ThreeRootEnhanced" if ENHANCED else "Raw140ThreeRoot"
if ENHANCED:
    NS += "Enhanced"
EXPECTED = [14,15,17,45,46,47,48,49,50,187,263,264,265,266,294,296,297,300,301,364,396,399,402,403,405,407,463,464,465,467,487,489,490,563,564,612,613,614,617,619,620,621,731,748]

def main():
    roster = json.loads((UP / "raw140-residuals.json").read_text())["residuals"]
    roots = [(i, t) for i, t in enumerate(roster) if t.count("---") == 3]
    assert len(roster) == 814 and len(roots) == 95
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        sp.run(["g++", "-O3", "-std=c++20", "im-results/agent7-raw49/cut.cpp", "-o", str(d/"cut")], check=True)
        sp.run(["g++", "-O3", "-std=c++20", "im-results/agent19-raw40-cut/farbank.cpp", "-o", str(d/"farbank")], check=True)
        def classify(row):
            i, t = row
            p = d / str(i)
            sp.run([str(d/"cut"), t, "10000", "32", "3", str(p)], check=True, stdout=sp.DEVNULL)
            return i, t, json.loads(p.with_suffix(".json").read_text()), p.with_suffix(".open").read_text().splitlines()
        with cf.ThreadPoolExecutor(max_workers=4) as pool:
            results = list(pool.map(classify, roots))
        opens = sorted({o for _, _, _, os in results for o in os})
        bank_input = "".join(f"{i} {t.replace('_', '')}\n" for i,t in enumerate(opens))
        bank = sp.run([str(d/"farbank"), "5"], input=bank_input, text=True, capture_output=True, check=True)
        far = {opens[int(i)]: code for i,code in (line.split() for line in bank.stdout.splitlines())}
        assert len(opens) == 1009 and len(far) == 775
        baseline = [(i,t,tree) for i,t,tree,os in results if all(o in far for o in os)]
        assert [i for i,_,_ in baseline] == EXPECTED
        blocks = {}
        if ENHANCED:
            extra = json.loads((DIR/"three-root-extra-witnesses.json").read_text())
            digest = hashlib.sha256("".join(f"{i} {t}\n" for i,t in enumerate(opens)).encode()).hexdigest()
            assert digest == extra["open_roster_sha256"]
            for i, code in extra["far"].items():
                table = opens[int(i)]
                assert table not in far
                core.far_data(table, code)
                far[table] = code
            blocks = {opens[int(i)]: int(i) for i in extra["block"]}
            assert len(far) == 890 and len(blocks) == 116 and not set(far).intersection(blocks)
            assert [i for i,t in enumerate(opens) if t not in far and t not in blocks] == extra["unresolved"]
        closed = [(i,t,tree) for i,t,tree,os in results if all(o in far or o in blocks for o in os)]
        pending = [{"id":i,"table":t,"open":[o for o in os if o not in far and o not in blocks]} for i,t,_,os in results if any(o not in far and o not in blocks for o in os)]
        if ENHANCED:
            assert len(closed) == 93 and [p["id"] for p in pending] == [615,622]
            needed = {o for i,t,tree,os in results if i not in EXPECTED and all(o in far or o in blocks for o in os) for o in os if o in blocks}
            sys.path.insert(0,str(DIR.parent/"agent13-block-far"))
            from generate_multi import generate
            imports = ["import ZipThreeHoleAudit","import BlockFARBridge"]
            body = ["namespace BB6.Agent15Raw140ThreeBlocks","open BB6Coverage BB6.Agent31ThreeHole"]
            for table in sorted(needed):
                i = blocks[table]
                width,cap,mod,runs,flip,mode = extra["block"][str(i)]
                name = f"A15ThreeBlock{i:04}"
                generate(table,DIR,width=width,cap=cap,mod=mod,runs=runs,flip=flip,name=name,left_mode=mode,minimize_left=True)
                imports.append("import "+name+"Proof")
                codes = [24 if a=="---" else 4*(ord(a[2])-65)+2*int(a[0])+int(a[1]=="R") for a in core.parse(table)]
                ns = ("BB6BlockFAR2." if width==2 else "BB6BlockFAR.")+name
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
                body.append(f"""
namespace B{i}
def p : PartialMachine := FAR.fromCodes {codes}
theorem table_eq : BB6BlockFAR.partialTable {ns}.machine = {reflected} :=
  tableOK_sound _ _ (by decide)
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
{result}
#print axioms never
end B{i}
""")
            (DIR/"Raw140ThreeEnhancedBlocks.lean").write_text("\n".join(imports+body+["end BB6.Agent15Raw140ThreeBlocks",""]))
            # The accepted 44-Cover run already checks these leaves. Reuse it
            # and only emit additional 49 proof-bearing cylinder audits.
            closed = [row for row in closed if row[0] not in EXPECTED]
            assert len(closed) == 49
        else:
            assert [i for i,_,_ in closed] == EXPECTED
            assert len(pending) == 51
        names = []
        for offset in range(0,len(closed),8):
            name = f"{PREFIX}{offset//8:02}"
            names.append(name)
            body = core.HEADER + "".join(core.theorem(i,t,tree,far,blocks) for i,t,tree in closed[offset:offset+8]) + "\nend BB6.Agent10Raw140Deep\n"
            (DIR/(name+".lean")).write_text(("import Raw140ThreeEnhancedBlocks\n" if ENHANCED else "") + body.replace("BB6.Agent10Raw140Deep",NS).replace("BB6.Agent10Raw140Block","BB6.Agent15Raw140ThreeBlocks"))
        body = "".join(f"import {n}\n" for n in names) + f"""
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NS}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole
structure Closed where
  table : PartialMachine
  safe : Cover (WeightedBound 10000) table
def closed : List Closed := [
""" + ",\n".join(f"  ⟨R{i}.p, R{i}.cover⟩" for i,_,_ in closed) + f"""
]
theorem closed_count : closed.length = {len(closed)} := by decide
theorem matches_sound (p : PartialMachine)
    (h : closed.any (fun c => tableOK p c.table) = true) :
    Cover (WeightedBound 10000) p := by
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
  have he := tableOK_sound p c.table hc
  rw [he]
  exact c.safe
#print axioms closed_count
#print axioms matches_sound
end {NS}
"""
        (DIR/(PREFIX+"Covers.lean")).write_text(body)
        summary = {"bound":10000,"roots":len(roots),"farbank_depth":5,"open_count":len(opens),"far_count":len(far),"closed":[{"id":i,"table":t} for i,t,_ in closed],"pending":pending,"far":far}
        (DIR/("raw140-three-root-enhanced-summary.json" if ENHANCED else "raw140-three-root-summary.json")).write_text(json.dumps(summary,indent=2)+"\n")
        print(f"emitted {len(closed)} Covers; FAR {len(far)}/{len(opens)} descendants; block {len(blocks)}; pending roots {len(pending)}")

if __name__ == "__main__":
    main()
