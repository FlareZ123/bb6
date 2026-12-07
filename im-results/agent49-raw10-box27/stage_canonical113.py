#!/usr/bin/env python3
"""Stage accepted Box27 closures and emit a small exact successor theorem.

No child search is rerun. A source root's actual theorem type supplies its
numeric bound, and Lean checks each lift and the finite cardinality.
"""
from pathlib import Path
import json, re, sys, shutil
from stage_canonical117 import sha256, module_index, resolve_source

BASE = "Box27CanonicalAfter14V03V04V20"
VALUES = (1, 3, 4, 6)

def main(inputs, output):
    output.mkdir(parents=True, exist_ok=False)
    index = module_index()
    expected = {"base": BASE, **{f"v{v:02}": f"Box27Orbit16V{v:02}Source" for v in VALUES}}
    seen = {}
    bounds = {}
    for key, root in expected.items():
        closure = inputs / key / "closure"
        manifest = json.loads((closure / "manifest.json").read_text())
        entries = {e["module"]: e for e in manifest["modules"]}
        assert root in entries, (key, root)
        for module, e in entries.items():
            rel = Path(*module.split(".")).with_suffix(".lean")
            source = closure / rel
            digest = e["source_sha256"]
            assert source.is_file() and sha256(source) == digest, (key, module)
            if module in index:
                current = resolve_source(module, index)
                if module == root:
                    assert sha256(current) == digest, (key, module, "changed root")
                continue
            if module in seen:
                assert seen[module] == digest, ("conflicting generated source", key, module)
            else:
                target = output / rel
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(source, target)
                seen[module] = digest
        if key != "base":
            v = int(key[1:])
            t = (closure / (root + ".lean")).read_text()
            m = re.search(r"theorem source_bound .*?CanonicalFrontier\.child 16 "+str(v)+r" m\) : WeightedBound (\d+) m := by", t)
            assert m, (root, "source_bound signature not found")
            bounds[v] = int(m.group(1))
    B = max([1687, *bounds.values()])
    tests = " ∨ ".join(f"v = {v}" for v in VALUES)
    imports = "\n".join(f"import {m}" for m in expected.values())
    # One direct split per removed exact key. No Boolean count is trusted.
    cases = ""
    for i, v in enumerate(VALUES):
        indent = "    " + "  " * i
        cases += f"{indent}by_cases h{v} : d = 16 ∧ v = {v}\n"
        cases += f"{indent}· rcases h{v} with ⟨rfl,rfl⟩\n"
        cases += f"{indent}  exact liftBound B {bounds[v]} (by omega) 16 {v} BB6.Agent49.Box27Orbit16V{v:02}.source_bound\n"
        cases += f"{indent}· "
        # Next by_cases is after the bullet; construct indentation below.
        cases = cases.rstrip() + "\n"
    indent = "    " + "  "*len(VALUES)
    cases += f"{indent}have hnot : ¬ (d = 16 ∧ ({tests})) := by\n"
    cases += f"{indent}  intro hbad\n{indent}  rcases hbad with ⟨hd,hv⟩\n"
    cases += f"{indent}  rcases hv with " + " | ".join(["hv"]*len(VALUES)) + "\n"
    for v in VALUES:
        cases += f"{indent}  · exact h{v} ⟨hd,hv⟩\n"
    cases += f"{indent}exact h d v (by simp [remaining113, hr117, hnot])\n"
    # Replace isolated bullets plus following indentation by conventional Lean syntax.
    cases = re.sub(r"(?m)^( +)·\s*\n\1  ", r"\1· ", cases)
    text = f"""{imports}

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.Box27Canonical113
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent49Box BB6.Agent49BoxBridge
open BB6.Agent49.Box27CanonicalFrontier (canonicalKeys)
open BB6.Agent49.Box27CanonicalD12Reduction (ChildBound liftBound)
open BB6.Agent49.{BASE} (remaining117 cover_iff_remaining117)

def remaining113 (d v : Fin 25) : Bool :=
  remaining117 d v && !decide (d = 16 ∧ ({tests}))

theorem remainingCount113 :
    (canonicalKeys.filter (fun (d,v) => remaining113 d v)).length = 113 := by
  decide

theorem cover_iff_remaining113 (B : Nat) (hB : {B} ≤ B) :
    (∀ m, Fits raw10Remainder[27]! m → WeightedBound B m) ↔
    (∀ d v : Fin 25, remaining113 d v = true → ChildBound B d v) := by
  have h117 := cover_iff_remaining117 B (by omega)
  constructor
  · intro h d v hr
    have hr117 : remaining117 d v = true := by
      simp [remaining113] at hr
      exact hr.1
    exact (h117.mp h) d v hr117
  · intro h
    apply h117.mpr
    intro d v hr117
{cases}
#print axioms remainingCount113
#print axioms cover_iff_remaining113
end BB6.Agent49.Box27Canonical113
"""
    (output / "Box27Canonical113.lean").write_text(text)
    (output / "successor.json").write_text(json.dumps({"bounds": bounds, "threshold":B}, indent=2)+"\n")
    print(text)
if __name__ == "__main__":
    main(*(Path(x).resolve() for x in sys.argv[1:]))
