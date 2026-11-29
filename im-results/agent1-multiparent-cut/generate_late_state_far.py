#!/usr/bin/env python3
"""Discover late-state and finite two-stack invariant certificates for open leaves.

The discovery is untrusted; every emitted leaf has an independently checked
Lean proof, and the parent cut checks exact table equality.
"""
import json
import sys
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "agent49-raw10-box27"))
import generate_slice as gs
from far_phase_descriptors import phase_blocks, PHASE_SPECS
from far_trim import minimize


def decode(table):
    if len(table) != 36:
        raise ValueError(table)
    return [-1 if m == "---" else 1+4*(ord(m[2])-65)+2*int(m[0])+int(m[1]=="R")
            for m in (table[i:i+3] for i in range(0,36,3))]


def enters(row, limit):
    states = set(range(6))
    while True:
        nxt = {q for q in states if all(v > 0 and (v-1)//4 in states
                                         for v in row[2*q:2*q+2])}
        if nxt == states:
            break
        states = nxt
    if not states:
        return None
    mask = sum(1 << q for q in states)
    l = r = a = q = 0
    for n in range(limit+1):
        if q in states:
            return n, mask
        v = row[2*q+a]
        if v <= 0:
            return None
        v -= 1
        w, q = (v>>1)&1, v>>2
        if v&1:
            l, a, r = 2*l+w, r&1, r>>1
        else:
            r, a, l = 2*r+w, l&1, l>>1
    return None


SPECS = [("gram",k) for k in range(1,11)] + [
    ("rle",*s) for s in sorted(product(range(1,5),range(1,5),range(1,5)),
                               key=lambda s:(s[0]*(s[1]+s[2]-1),s))]


def block_rle(width, runs, cap, mod):
    """Finite bit-push descriptor: collect fixed-width blocks from the
    outermost nonzero cell, then remember a capped/periodic run suffix.
    Initial exterior zero pushes stay at the blank descriptor.

    This is only untrusted certificate discovery. The emitted inverse-push
    graph and all reachable abstract states are checked by TwoSidedAutomata.
    """
    def push(x, b):
        k, v, rs = x
        if not k and not rs and not v and not b:
            return x
        a = 2*v+b
        if k+1 < width:
            return k+1, a, rs
        if rs and rs[0][0] == a:
            j = rs[0][1]
            return 0, 0, ((a, j+1 if j < cap+mod-1 else cap),)+rs[1:]
        return 0, 0, ((a,1),)+rs[:runs-1]
    return (0,0,()), push


# Opt-in fallback after the established descriptor bank. This order solves
# all remaining 0RA and 1RB diagnostic leaves at small abstract-state counts.
EXTRA_SPECS = [
    ("block_rle", *s) for s in sorted(
        product(range(2,7),range(1,6),range(1,5),range(1,6)),
        key=lambda s:(s[0]*s[1]*(s[2]+s[3]-1),s))
] + [
    ("rle", *s) for s in sorted(
        (s for s in product(range(1,8),repeat=3) if max(s)>4),
        key=lambda s:(s[0]*(s[1]+s[2]-1),s))
]


def far(row, extra=False, phase=False):
    for s in SPECS + (PHASE_SPECS if phase else []) + (EXTRA_SPECS if extra else []):
        if s[0] == "block_rle":
            desc = block_rle(*s[1:])
        elif s[0] == "phase_blocks":
            desc = phase_blocks(*s[1:])
        else:
            desc = getattr(gs,s[0])(*s[1:])
        cert = gs.learn(row, desc, limit=50000 if extra else 20000)
        if cert is not None:
            return s, cert
    return None


def table_source(name,row):
    lines = [f"def {name} : PartialMachine := fun s =>",
             "  match s.1.val, s.2 with"]
    for i,v in enumerate(row):
        if v < 0:
            continue
        v -= 1
        lines.append(f"  | {i//2},{gs.boolean(i%2)} => some (some ⟨{gs.boolean((v>>1)&1)},{gs.boolean(v&1)},{v>>2}⟩)")
    return "\n".join(lines + ["  | _,_ => none",""])


def main():
    open_file, out, parent, limit = Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], int(sys.argv[4])
    bound = int(sys.argv[5]) if len(sys.argv) > 5 else 1000
    mode = sys.argv[6].split(",") if len(sys.argv) > 6 else []
    extra = "block-rle" in mode
    phase = "phase-rle" in mode
    quotient = "context-quotient" in mode
    compression = {"certificates_replaced": 0, "original_bytes": 0, "emitted_bytes": 0}
    generated = out / "generated"
    generated.mkdir(parents=True, exist_ok=True)
    targets, missing, stats = [], [], {"late_state":0,"far":0}
    specs_used = {}
    for table in dict.fromkeys(open_file.read_text().split()):
        row = decode(table)
        state = enters(row,limit)
        result = None if state else far(row, extra, phase)
        if state is None and result is None:
            missing.append(table)
            continue
        i = len(targets)
        mod = parent.title() + f"AutoLeaf{i//24:03}"
        source = f"sourceTable_{i:04}"
        safe = f"safe_{i:04}"
        path = generated / (mod+".lean")
        if i % 24 == 0:
            path.write_text("import LateStateClosure\nimport TwoSidedAutomata\nimport WeightedTNF\n"
                            "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
                            f"namespace BB6Generated.{mod}\nopen BB6Coverage BB6.Agent13BlankDelay\n")
        body = table_source(source,row)
        if state:
            n,mask = state
            proof = f"BB6.Agent9LateStateClosure.sound {source} {n} {mask} (by decide) m hm"
            stats["late_state"] += 1
        else:
            spec, cert = result
            cert_name = f"cert_{i:04}"
            cert_source = gs.cert(cert)
            if quotient:
                candidate = gs.cert(minimize(row, cert, gs.cert))
                original_bytes = len(cert_source.encode("utf-8"))
                candidate_bytes = len(candidate.encode("utf-8"))
                compression["original_bytes"] += original_bytes
                if candidate_bytes < original_bytes:
                    cert_source = candidate
                    compression["certificates_replaced"] += 1
                compression["emitted_bytes"] += len(cert_source.encode("utf-8"))
            body += f"def {cert_name} : BB6.Agent4Automata.Cert := {cert_source}\n"
            proof = f"BB6.Agent4Automata.never {source} {cert_name} (by decide) m hm"
            stats["far"] += 1
            k = ",".join(map(str,spec))
            specs_used[k] = specs_used.get(k,0)+1
        body += (f"theorem {safe} (m : Machine) (hm : compatible {source} m) : WeightedBound {bound} m :=\n"
                 f"  weighted_never {bound} m ({proof})\n#print axioms {safe}\n")
        with path.open("a") as f:
            f.write(body)
        targets.append({"table":table,"module":mod,"source_table":source,
                        "kind":"static","import_module":mod,
                        "safe":f"BB6Generated.{mod}.{safe}"})
    for mod in dict.fromkeys(t["module"] for t in targets):
        with (generated/(mod+".lean")).open("a") as f:
            f.write(f"end BB6Generated.{mod}\n")
    (out/"late_targets.json").write_text(json.dumps(targets,indent=2)+"\n")
    summary = dict(stats, unresolved=missing, far_specs=specs_used)
    if quotient:
        summary["context_quotient"] = compression
    (out/"late_state_far_summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
