"""Generate complete weighted Covers for three-hole leaves of the nine-hole Raw140 cut.

Reuses the original exact cut/FAR candidate generators and Lean audit checker.
Search output is untrusted until the generated source is kernel checked.
Run from the repository root: python im-results/agent15-raw140-canonical37/generate_three_root.py
"""
import concurrent.futures as cf
import json
from pathlib import Path
import subprocess as sp
import sys
import tempfile

DIR = Path(__file__).resolve().parent
UP = DIR.parent / "agent10-nov26-cryptids"
sys.path.insert(0, str(UP))
import generate_raw140_deep as core

NS = "BB6.Agent15Raw140ThreeRoot"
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
        closed = [(i,t,tree) for i,t,tree,os in results if all(o in far for o in os)]
        pending = [{"id":i,"table":t,"open":[o for o in os if o not in far]} for i,t,_,os in results if any(o not in far for o in os)]
        assert len(opens) == 1009 and len(far) == 775, (len(opens),len(far))
        assert [i for i,_,_ in closed] == EXPECTED
        assert len(pending) == 51
        names = []
        for offset in range(0,len(closed),8):
            name = f"Raw140ThreeRoot{offset//8:02}"
            names.append(name)
            body = core.HEADER + "".join(core.theorem(i,t,tree,far,{}) for i,t,tree in closed[offset:offset+8]) + "\nend BB6.Agent10Raw140Deep\n"
            (DIR/(name+".lean")).write_text(body.replace("BB6.Agent10Raw140Deep",NS))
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
        (DIR/"Raw140ThreeRootCovers.lean").write_text(body)
        summary = {"bound":10000,"roots":len(roots),"farbank_depth":5,"open_count":len(opens),"far_count":len(far),"closed":[{"id":i,"table":t} for i,t,_ in closed],"pending":pending,"far":far}
        (DIR/"raw140-three-root-summary.json").write_text(json.dumps(summary,indent=2)+"\n")
        print(f"closed {len(closed)}/{len(roots)} roots; FAR {len(far)}/{len(opens)} descendants; pending {len(pending)}")

if __name__ == "__main__":
    main()
