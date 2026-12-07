#!/usr/bin/env python3
"""Stage accepted Box27 closures and emit a small exact successor theorem.

No child search is rerun. A source root's actual theorem type supplies its
numeric bound, and Lean checks each lift and the finite cardinality.
"""
from pathlib import Path
import json, re, sys, shutil
from stage_canonical117 import sha256, module_index, resolve_source

BASE = "Box27Canonical113"
ALLOWED = {5, 7, 8, 17, 18, 19, 20}

def main(inputs, output, values):
    if not values or len(set(values)) != len(values) or not set(values) <= ALLOWED:
        raise ValueError(f'not a nonempty distinct subset of remaining D16 keys: {values}')
    VALUES = tuple(sorted(values))
    N = 113 - len(VALUES)
    NAME = 'Box27CanonicalAfter16' + ''.join(f'V{v:02d}' for v in VALUES)
    previous = json.loads((inputs / 'base' / 'staged' / 'successor.json').read_text())
    previous_bound = int(previous['threshold'])
    if previous_bound < 1687:
        raise ValueError('invalid canonical113 threshold')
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
    B = max([previous_bound, *bounds.values()])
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
    cases += f"{indent}exact h d v (by simp [remainingNext, hr113, hnot])\n"
    # Replace isolated bullets plus following indentation by conventional Lean syntax.
    cases = re.sub(r"(?m)^( +)·\s*\n\1  ", r"\1· ", cases)
    text = f"""{imports}

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.{NAME}
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent49Box BB6.Agent49BoxBridge
open BB6.Agent49.Box27CanonicalFrontier (canonicalKeys)
open BB6.Agent49.Box27CanonicalD12Reduction (ChildBound liftBound)
open BB6.Agent49.{BASE} (remaining113 cover_iff_remaining113)

def remainingNext (d v : Fin 25) : Bool :=
  remaining113 d v && !decide (d = 16 ∧ ({tests}))

theorem remainingCountNext :
    (canonicalKeys.filter (fun (d,v) => remainingNext d v)).length = {N} := by
  decide

theorem cover_iff_remainingNext (B : Nat) (hB : {B} ≤ B) :
    (∀ m, Fits raw10Remainder[27]! m → WeightedBound B m) ↔
    (∀ d v : Fin 25, remainingNext d v = true → ChildBound B d v) := by
  have h113 := cover_iff_remaining113 B (by omega)
  constructor
  · intro h d v hr
    have hr113 : remaining113 d v = true := by
      simp [remainingNext] at hr
      exact hr.1
    exact (h113.mp h) d v hr113
  · intro h
    apply h113.mpr
    intro d v hr113
{cases}
#print axioms remainingCountNext
#print axioms cover_iff_remainingNext
end BB6.Agent49.{NAME}
"""
    (output / (NAME + ".lean")).write_text(text)
    (output / "successor.json").write_text(json.dumps({"module": NAME, "bounds": bounds, "threshold":B, "remaining_count":N, "removed_d16":list(VALUES), "base_threshold":previous_bound}, indent=2)+"\n")
    print(text)
if __name__ == "__main__":
    if len(sys.argv) < 4:
        raise SystemExit("usage: stage_canonical_after16.py INPUTS OUTPUT VALUE...")
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), [int(v) for v in sys.argv[3:]])
