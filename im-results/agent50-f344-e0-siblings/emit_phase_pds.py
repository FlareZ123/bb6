#!/usr/bin/env python3
"""Replay fixed phase-aware PDS descriptors, not a discovery grid.

The PDS candidate is untrusted: emit_radix independently derives a finite
inductive invariant from its actual deterministic DFA arrays. The Lean source
gate checks this invariant against the literal partial machine.
"""
import json, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"agent30-raw133-0la-neighbor"))
sys.path.insert(0,str(HERE.parent/"agent11-raw56-radix"))
from pds_descriptor import descriptor
from emit_radix import emit

def build(out, modules):
    out = Path(out)
    out.mkdir(parents=True,exist_ok=True)
    specs = json.loads((HERE/"phase_pds_specs.json").read_text())
    for module in modules:
        s=specs[module]
        d=descriptor(s["table"],s["abstract"],s["reverse"],cap=300000)
        assert d["counts"] == s["counts"],(module,d["counts"],s["counts"])
        kind,dl,dr=d["result"][1]
        assert kind=="explicitPair"
        ns="BB6.Agent50"+module
        assert emit(s["table"],dl,dr,out/(module+".lean"),ns)==tuple(s["counts"][2:])
        (out/(module+".witness.json")).write_text(json.dumps(d,sort_keys=True,indent=2)+"\n")
        print(module, d["counts"], flush=True)

if __name__=="__main__":
    build(sys.argv[1],sys.argv[2:])
