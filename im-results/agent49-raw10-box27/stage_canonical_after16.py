#!/usr/bin/env python3
"""Stage accepted Box27 closures and emit a small exact successor theorem.

No child search is rerun. A source root's actual theorem type supplies its
numeric bound, and Lean checks each lift and the finite cardinality.
"""
from pathlib import Path
import json, re, sys, shutil
from stage_canonical117 import sha256, module_index, resolve_source

BASE = "Box27Canonical113"
ALLOWED = ({(16, v) for v in (5, 7, 8, 17, 18, 19, 20)}
           | {(2, v) for v in (1, 3, 4, 6, 8, 12, 13, 15, 17, 18, 19, 20)}
           | {(14,19), (3,13)})

def parse_key(s):
    if s.isdigit():
        return (16,int(s))
    d,v = s.split("v")
    return int(d),int(v)

def key_name(d,v):
    return f'd{d:02}v{v:02}'

def root_name(d,v):
    return f'Box27Orbit{d:02}V{v:02}Source'

def main(inputs, output, values):
    if not values or len(set(values)) != len(values) or not set(values) <= ALLOWED:
        raise ValueError(f'not a nonempty distinct subset of remaining keys: {values}')
    VALUES = tuple(sorted(values))
    NAME = ('Box27CanonicalAfter16' + ''.join(f'V{v:02d}' for d,v in VALUES)
            if all(d == 16 for d,v in VALUES)
            else 'Box27CanonicalAfter' + ''.join(f'D{d:02d}V{v:02d}' for d,v in VALUES))
    previous = json.loads((inputs / 'base' / 'staged' / 'successor.json').read_text())
    base = previous.get("module", BASE)
    prior_count = int(previous.get("remaining_count", 113))
    already_removed = {tuple(x) for x in previous.get("all_removed_keys", previous.get("removed_keys", []))}
    if set(VALUES) & already_removed:
        raise ValueError(f"attempt to remove previously consumed keys: {set(VALUES) & already_removed}")
    if base != BASE and not re.fullmatch(r"Box27CanonicalAfter(?:16(?:V[0-9]{2})+|(?:D[0-9]{2}V[0-9]{2})+)", base):
        raise ValueError(f"unexpected predecessor {base}")
    if base != BASE and prior_count != 113-len(already_removed):
        raise ValueError("inconsistent predecessor count")
    N = prior_count - len(VALUES)
    all_removed = sorted(already_removed | set(VALUES))
    NAME = "Box27CanonicalAfter" + "".join(f"D{d:02}V{v:02}" for d,v in all_removed)
    remaining = "remaining113" if base == BASE else "remainingNext"
    cover = "cover_iff_remaining113" if base == BASE else "cover_iff_remainingNext"
    previous_bound = int(previous['threshold'])
    if previous_bound < 1687:
        raise ValueError('invalid canonical113 threshold')
    output.mkdir(parents=True, exist_ok=False)
    index = module_index()
    expected = {"base": base, **{key_name(d,v): root_name(d,v) for d,v in VALUES}}
    key_pairs = {key_name(d,v):(d,v) for d,v in VALUES}
    seen = {}
    bounds = {}
    for key, root in expected.items():
        closure = inputs / key / "closure"
        # Old D16-only local callers used vXX directories.
        if not closure.is_dir() and key.startswith("d16"):
            closure = inputs / key[3:] / "closure"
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
            d,v = key_pairs[key]
            t = (closure / (root + ".lean")).read_text()
            m = re.search(r"theorem source_bound .*?CanonicalFrontier\.child "+str(d)+" "+str(v)+r" m\) : WeightedBound (\d+) m := by", t)
            assert m, (root, "source_bound signature not found")
            bounds[d,v] = int(m.group(1))
    B = max([previous_bound, *bounds.values()])
    tests = " ∨ ".join(f"(d = {d} ∧ v = {v})" for d,v in VALUES)
    imports = "\n".join(f"import {m}" for m in expected.values())
    cases = f"    by_cases hremoved : {tests}\n"
    if len(VALUES) > 1:
        cases += "    · rcases hremoved with " + " | ".join(["h"]*len(VALUES)) + "\n"
        for d,v in VALUES:
            cases += f"      · rcases h with ⟨rfl,rfl⟩\n"
            cases += f"        exact liftBound B {bounds[d,v]} (by omega) {d} {v} BB6.Agent49.Box27Orbit{d:02}V{v:02}.source_bound\n"
    else:
        d,v = VALUES[0]
        cases += f"    · rcases hremoved with ⟨rfl,rfl⟩\n"
        cases += f"      exact liftBound B {bounds[d,v]} (by omega) {d} {v} BB6.Agent49.Box27Orbit{d:02}V{v:02}.source_bound\n"
    cases += f"    · exact h d v (by simp [remainingNext, hr113, hremoved])\n"
    text = f"""{imports}

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent49.{NAME}
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent49Box BB6.Agent49BoxBridge
open BB6.Agent49.Box27CanonicalFrontier (canonicalKeys)
open BB6.Agent49.Box27CanonicalD12Reduction (ChildBound liftBound)

-- Qualify predecessor predicates to avoid same-name shadowing.
abbrev remainingPrev := BB6.Agent49.{base}.{remaining}
abbrev coverPrev := BB6.Agent49.{base}.{cover}

def remainingNext (d v : Fin 25) : Bool :=
  remainingPrev d v && !decide ({tests})

theorem remainingCountNext :
    (canonicalKeys.filter (fun (d,v) => remainingNext d v)).length = {N} := by
  decide

theorem cover_iff_remainingNext (B : Nat) (hB : {B} ≤ B) :
    (∀ m, Fits raw10Remainder[27]! m → WeightedBound B m) ↔
    (∀ d v : Fin 25, remainingNext d v = true → ChildBound B d v) := by
  have h113 := coverPrev B (by omega)
  constructor
  · intro h d v hr
    have hr113 : remainingPrev d v = true := by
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
    (output / "successor.json").write_text(json.dumps({"module": NAME, "bounds": {key_name(d,v):b for (d,v),b in bounds.items()}, "threshold":B, "remaining_count":N, "removed_keys":list(VALUES), "all_removed_keys":all_removed, "predecessor_module":base, "removed_d16":[v for d,v in VALUES if d==16], "base_threshold":previous_bound}, indent=2)+"\n")
    print(text)
if __name__ == "__main__":
    if len(sys.argv) < 4:
        raise SystemExit("usage: stage_canonical_after16.py INPUTS OUTPUT KEY... (legacy V or DvV)")
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), [parse_key(v) for v in sys.argv[3:]])
