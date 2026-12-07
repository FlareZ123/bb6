#!/usr/bin/env python3
"""Assemble the complete Raw36 D1=0LA canonical tree using weighted semantic cuts.

Input artifacts are untrusted candidate data; every generated region is checked
against the original Lean source semantics. A large exact weighted first-hole
bound is an external semantic leaf, never a primitive simulation request.
"""
import argparse, gzip, hashlib, json, sys
from pathlib import Path
from itertools import product

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "agent7-raw36-b1le"))
from stack_candidates import generate
sys.path.insert(0, str(HERE.parent / "agent7-raw36-transfer"))
from emit import masks
from pump_emit import build as pump_build
from long_epoch_certificate import emit as epoch_emit
from joint_exposure import build as joint_build

B = 53257978073992281
DIGEST = "d3cff2c1257272d8af4c8087906589d4623f41dcd8cd3de98e2ae7f71d8d8ff0"
PARENT = "1RB---1RC---0RD---0LD0LA------------"
MOVES = ["".join(x) for x in product("01", "LR", "ABCDEF")]
STEM = "Raw36D100Semantic"
NS = "BB6.Agent7Raw36D100"
HEAD = f"""set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NS}
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent8TNFPath
open BB6.Agent50TNFPilot BB6.Agent31ThreeHole BB6.Agent10ZipAudit
open BB6.Agent29CanonicalFast BB6.Agent29FastZipWeight
open BB6.Agent19CanonicalPartial
open BB6.Agent7D100WeightedSplit
"""
END = f"\nend {NS}\n"
# External proofs are indexed by exact transition table, never by roster ordinal.
SPECIAL = {
    "1RB0LE1RC1LD0RD0RB0LD0LA1LA0RF1RE---":
        ("h", "D100CountdownNever", "BB6.Agent7D100Countdown"),
    "1RB1LA1RC1LE0RD0LB0LD0LA---0LF1LC0RA":
        ("h", "D100UnaryDouble", "BB6.Agent7D100UnaryDouble"),
    "1RB1LA1RC1LE0RD1RE0LD0LA1RF0LB1LD---":
        ("b", "D100FiniteF1Trace", "BB6.Agent7D100FiniteF1.table",
         "BB6.Agent7D100FiniteF1.bound", 4672264),
    "1RB1LA1RC1LE0RD1RF0LD0LA---0LB1LD1RB":
        ("b", "D100DelayedBound", "BB6.Agent7D100Delayed.table",
         "BB6.Agent7D100DelayedBound.bound", B),
    "1RB1RE1RC---0RD1RA0LD0LA1LD0RF0RE1RC":
        ("h", "LongEpochNever", "BB6.Agent7D100LongEpoch"),
    "1RB1RE1RC1LF0RD1RF0LD0LA1LA1LE---0LB": ("j", "F0"),
    "1RB1LE1RC---0RD1RF0LD0LA0LB0LA1LA1RB": ("j", "B1"),
}

def norm(s):
    return s.replace("_", "")

def parse(s):
    s = norm(s)
    assert len(s) == 36
    return tuple(s[i:i+3] for i in range(0, 36, 3))

def raw(p):
    return "".join(p)

def refine(p, s, mv):
    return p[:s] + (mv,) + p[s+1:]

def slot(s):
    return f"({s//2},{str(bool(s%2)).lower()})"

def move(mv):
    return f"⟨{str(mv[0]=='1').lower()},{str(mv[1]=='R').lower()},{ord(mv[2])-65}⟩"

def farterm(p, code):
    rev, n, D, L, R, z = masks(code, raw(p))
    return f".far {str(bool(rev)).lower()} {n} ⟨0,{D},{L},{R},{z}⟩"

def rows(path):
    d = json.loads(path.read_text())
    return d.items() if isinstance(d, dict) else d

def load(census, far, ngram, structured):
    got = json.load(gzip.open(census, "rt"))
    keys = sorted(map(norm, got["opens"]))
    assert norm(got["parent"]) == PARENT and got["cut"] == 4
    assert len(keys) == len(set(keys)) == 2255
    assert hashlib.sha256("\n".join(keys).encode()).hexdigest() == DIGEST
    f = {norm(t): ("f", v) for t, v in
         (line.split() for line in far.read_text().splitlines() if line.strip())}
    n = {norm(t): v for t, v in rows(ngram)}
    s = {norm(t): v for t, v in rows(structured)}
    assert (len(f), len(n), len(s)) == (1773, 883, 268)
    assert len(f.keys() & n.keys()) == 706 and not s.keys() & (f.keys() | n.keys())
    evidence = s | n | f
    assert len(evidence) == 2218
    for file in ("d100-new-modular.json", "d100-new-modular-extra.json",
                 "d100-new-phase-ten.json", "d100-new-phase-two.json"):
        for t, v in rows(HERE/file):
            k = norm(t)
            assert k not in evidence
            evidence[k] = v
    assert len(evidence) == 2241
    for t in (HERE/"d100-new-pumps.txt").read_text().splitlines():
        k = norm(t)
        assert k not in evidence
        evidence[k] = ("pumping", t)
    assert len(evidence) == 2248 and not evidence.keys() & SPECIAL.keys()
    evidence.update(SPECIAL)
    assert evidence.keys() == set(keys), (set(keys)-evidence.keys(), evidence.keys()-set(keys))
    assert got["stats"]["score"] <= B
    return got, evidence

def subtree_keys(t):
    if t[0] == "open":
        return {norm(t[1])}
    if t[0] == "split":
        return set().union(*(subtree_keys(k) for k in t[3]))
    return set()

def write(out, module, imports, body):
    (out/(module+".lean")).write_text(
        "".join(f"import {m}\n" for m in sorted(set(imports))) + HEAD + "\n".join(body) + END)

def generate_cover(got, evidence, out, target="all", small=280, shard=3000, index=0, bound=B,
                   unresolved=None):
    """Optionally consume one exact literal as an explicit theorem premise.

    unresolved is (normalized table, module, fully qualified table constant).
    Every dependent proof receives the same hypothesis; no axiom or opaque
    certificate is introduced. Use separate module/namespace identities so
    a later unconditional root may safely import the conditional closure.
    """
    stem = f"Raw36D1{index:02d}Semantic" + ("Exact" if unresolved else "")
    ns = f"BB6.Agent7Raw36D1{index:02d}" + ("Exact" if unresolved else "")
    affected_ids = set()
    if unresolved:
        assert target == "all", "exact conditional generation must consume every child"
        unresolved_key, unresolved_module, unresolved_table = unresolved
        assert norm(unresolved_key) == unresolved_key and len(unresolved_key) == 36
        assert unresolved_key not in evidence
        assert unresolved_key in {norm(t) for t in got["opens"]}
        assert set(evidence) | {unresolved_key} == {norm(t) for t in got["opens"]}
        evidence = dict(evidence)
        evidence[unresolved_key] = ("u",)
        def mark(t):
            hit = (t[0] == "open" and norm(t[1]) == unresolved_key
                   or t[0] == "split" and any(mark(k) for k in t[3]))
            if hit:
                affected_ids.add(id(t))
            return hit
        assert mark(got["tree"]), "literal absent from exact tree"
    else:
        unresolved_key = None
    def premise(t):
        return id(t) in affected_ids
    def binder(t):
        if not premise(t):
            return ""
        return f" (hResidual : ∀ m, compatible {unresolved_table} m → WeightedBound {bound} m)"
    def use(t):
        return " hResidual" if premise(t) else ""
    assert norm(got["parent"]) == "1RB---1RC---0RD---0LD"+MOVES[index]+"------------"
    assert got["stats"]["score"] <= bound
    def write_module_source(out, module, imports, body):
        header = HEAD.replace(NS, ns)
        footer = END.replace(NS, ns)
        (out/(module+".lean")).write_text("".join(f"import {m}\n" for m in sorted(set(imports))) + header + "\n".join(body) + footer)
    out.mkdir(parents=True, exist_ok=True)
    P = parse(got["parent"])
    cut = got["cut"]
    tag, n, s, kids = got["tree"]
    assert tag == "split" and len(kids) == 24 and P[s] == "---" and s//2 < cut
    indices = [i for i in range(24) if i%6 <= cut]
    allkeys = set().union(*(subtree_keys(kids[i]) for i in indices))
    assert evidence.keys() <= allkeys
    complete = [i for i in indices if subtree_keys(kids[i]) <= evidence.keys()]
    targets = indices if target == "all" else complete if target == "covered" else [int(target)]
    assert set(targets) <= set(complete), (targets, complete)
    wanted = set().union(*(subtree_keys(kids[i]) for i in targets))

    # Only produce original sources needed by the selected child(s). Each
    # generated automata module is scoped by child, so future artifact merges
    # cannot silently identify distinct declarations.
    ext = {}
    ev = dict(evidence)
    if any(ev[k][0] == "j" for k in wanted):
        report = joint_build(out)
        names = {x["slot"]: x for x in report["leaves"]}
        for k in wanted:
            if ev[k][0] == "j":
                label = ev[k][1]
                x = names[label]
                ev[k] = ("b", "Raw36D100TwoBounds", x["namespace"]+".table",
                         "BB6.Agent7D100TwoBounds.bound"+label, x["bound"])
    if any(ev[k][0] == "h" and ev[k][1] == "LongEpochNever" for k in wanted):
        epoch_emit(out, 1200, 36)
    for k in sorted(wanted):
        v = ev[k]
        if v[0] == "pumping":
            ident = hashlib.sha256(k.encode()).hexdigest()[:12]
            module = stem+"P"+ident
            pump_ns = ns+"P"+ident
            pump_build(v[1], out/(module+".lean"), pump_ns)
            ev[k] = ("h", module, pump_ns)
    for i in targets:
        rr = [(k, ev[k]) for k in sorted(subtree_keys(kids[i]))
              if ev[k][0] not in ("h", "b", "f", "l", "c", "u")]
        prefix = stem+f"C{i:02d}"
        ext.update(generate(rr, out, prefix, ns+f".C{i:02d}Automata"))
    base = f"""abbrev rootTable : PartialMachine :=
  refine BB6.Agent29Raw36.parent (3,true) (some {move(MOVES[index])})
abbrev child (mv : Move) : PartialMachine := refine rootTable {slot(s)} (some mv)
"""
    write_module_source(out, stem+"Base", ["D100WeightedSplit"] + ([unresolved_module] if unresolved else []), [base])
    used = set()
    metrics = {}

    def measure(t):
        if id(t) not in metrics:
            ms = [measure(k) for k in t[3]] if t[0] == "split" else []
            special = t[0] == "open" and ev[norm(t[1])][0] in ("b", "u")
            metrics[id(t)] = (1+sum(x[0] for x in ms), special or any(x[1] for x in ms))
        return metrics[id(t)]

    def render(p, c, t, imports):
        tag, *x = t
        if tag == "cycle":
            e, k, r, b = x
            return f".cycle {e} {k} {str(r).lower()} ({b})"
        if tag == "last":
            n, s = x
            return f".last {n} {slot(s)}"
        if tag == "far":
            return farterm(p, x[0])
        if tag == "open":
            k = raw(p)
            assert parse(x[0]) == p and k not in used
            used.add(k)
            v = ev[k]
            if v[0] == "f":
                return farterm(p, v[1])
            if v[0] == "l":
                return f".last {v[1]} {slot(v[2])}"
            if v[0] == "c":
                return f".cycle {v[1]} {v[2]} {str(v[3]).lower()} ({v[4]})"
            assert v[0] not in ("b", "u")
            module, proof_ns = v[1:] if v[0] == "h" else ext[k]
            imports.add(module)
            return f".proven {proof_ns}.table {proof_ns}.never"
        assert tag == "split"
        n, s, kids = x
        assert len(kids) == 24 and p[s] == "---" and s//2 < c
        terms = []
        for j, (mv, k) in enumerate(zip(MOVES, kids)):
            if j%6 > c:
                assert k == ["skip"]
                terms.append(".last 0 (0,false)")
            else:
                terms.append(render(refine(p,s,mv), max(c,j%6+1), k, imports))
        return f".split {n} {slot(s)} (byMove [\n"+",\n".join(terms)+"])"

    for i in targets:
        prefix = stem+f"C{i:02d}"
        counter = 0
        mods = []

        def emit(p,c,t,pexpr,name,body,imports):
            nonlocal counter
            size, contains_bound = measure(t)
            signature = f"theorem {name}{binder(t)} : ∀ m, compatible {pexpr} m → WeightedBound {bound} m :="
            if t[0] == "open" and contains_bound:
                k = raw(p)
                assert parse(t[1]) == p and k not in used
                used.add(k)
                if ev[k][0] == "u":
                    assert unresolved and k == unresolved_key
                    # Kernel checks the exact literal table equality here.
                    body += [signature,
                             f"  externalBound {bound} {bound} {pexpr} {unresolved_table} (by decide) (by rfl) hResidual"]
                else:
                    _, module, q, proof, C = ev[k]
                    imports.add(module)
                    body += [signature,
                             f"  externalBound {bound} {C} {pexpr} {q} (by decide) (by rfl) {proof}"]
                return
            if size <= small and not contains_bound:
                term = render(p,c,t,imports)
                body += [f"def {name}Audit : Audit := {term}", signature,
                         f"  chunkBound {bound} {pexpr} {c} {name}Audit",
                         "    (by decide) (by rfl) (by rfl) (by rfl) (by rfl)"]
                return
            assert t[0] == "split", (t[0], size, contains_bound)
            _, n, s, kids = t
            assert len(kids) == 24 and p[s] == "---" and s//2 < c
            proofs = []
            for j,(mv,k) in enumerate(zip(MOVES,kids)):
                if j%6 > c:
                    assert k == ["skip"]
                    proofs.append("(by exact True.intro)")
                    continue
                pc = f"(refine {pexpr} {slot(s)} (some {move(mv)}))"
                counter += 1
                cn = f"c{i:02d}Part{counter}"
                if measure(k)[0] > shard or (size > shard and measure(k)[0] > small):
                    module = write_module(refine(p,s,mv),max(c,j%6+1),k,pc,cn)
                    imports.add(module)
                else:
                    emit(refine(p,s,mv),max(c,j%6+1),k,pc,cn,body,imports)
                proofs.append(f"(by exact {cn}{use(k)})")
            body += [signature, f"  splitBound24 {bound} {pexpr} {c} {n} {slot(s)}",
                     "    (by decide) (by rfl) (by rfl) (by rfl)",
                     *("    "+pr for pr in proofs)]

        def write_module(p,c,t,pexpr,name,root=False):
            body, imports = [], {stem+"Base"}
            emit(p,c,t,pexpr,name,body,imports)
            module = stem+f"Kid{i:02d}" if root else prefix+"_"+name
            if root:
                body += [f"#print axioms {name}"]
            write_module_source(out,module,imports,body)
            mods.append(module)
            return module

        name = f"kid{i:02d}_bound" + ("_from_residual" if premise(kids[i]) else "")
        write_module(refine(P,s,MOVES[i]),max(cut,i%6+1),kids[i],
                     f"(child {move(MOVES[i])})",name,True)
        print("child",i,"nodes",measure(kids[i])[0],"OPEN",len(subtree_keys(kids[i])),
              "modules",len(mods),flush=True)

    assert used == wanted, (wanted-used,used-wanted)
    root_module = stem+"Cover"
    if target == "all":
        proofs = [f"(by exact kid{i:02d}_bound"+("_from_residual hResidual" if premise(kids[i]) else "")+")" if i in indices else "(by exact True.intro)"
                  for i in range(24)]
        bound_name = "bound_from_residual" if unresolved else "bound"
        cover_name = "conditional_exact" if unresolved else "cover"
        body = [f"theorem {bound_name}{binder(got['tree'])} : ∀ m, compatible rootTable m → WeightedBound {bound} m :=",
                f"  splitBound24 {bound} rootTable {cut} {n} {slot(s)}",
                "    (by decide) (by rfl) (by rfl) (by rfl)",
                *("    "+pr for pr in proofs),
                f"theorem {cover_name}{binder(got['tree'])} : Cover (WeightedBound {bound}) rootTable := Cover.leaf rootTable ({bound_name}{use(got['tree'])})",
                f"#print axioms {cover_name}"]
        write_module_source(out,root_module,[stem+f"Kid{i:02d}" for i in indices],body)
    elif target == "covered":
        remaining = [i for i in indices if i not in targets]
        premises = [f"    (h{i:02d} : ∀ m, compatible (child {move(MOVES[i])}) m → WeightedBound {bound} m)"
                    for i in remaining]
        proofs = [f"(by exact kid{i:02d}_bound)" if i in targets
                  else f"(by exact h{i:02d})" if i in remaining else "(by exact True.intro)"
                  for i in range(24)]
        body = ["theorem conditional",
                *premises,
                f"    : Cover (WeightedBound {bound}) rootTable := by",
                "  apply Cover.leaf",
                f"  exact splitBound24 {bound} rootTable {cut} {n} {slot(s)}",
                "    (by decide) (by rfl) (by rfl) (by rfl)",
                *("    "+pr for pr in proofs),
                "#print axioms conditional"]
        write_module_source(out,stem+"Partial",[stem+"Base"]+[stem+f"Kid{i:02d}" for i in targets],body)
    report = {"parent":norm(got["parent"]),"bound":bound,"census_digest":hashlib.sha256("\n".join(sorted(allkeys)).encode()).hexdigest(),"target":target,
              "complete_indices": [i for i in complete if not premise(kids[i])], "missing_keys":len(allkeys-evidence.keys()) + int(unresolved is not None), "generated_indices":targets,
              "indices":indices,"covered_keys":len(used) - int(unresolved is not None),
              "child_open_counts":{str(i):len(subtree_keys(kids[i])) for i in indices},
              "source_files":len(list(out.glob("*.lean")))}
    if unresolved:
        affected = [i for i in indices if premise(kids[i])]
        assert len(affected) == 1
        report.update({"explicit_residual": unresolved_key,
                       "residual_table_constant": unresolved_table,
                       "conditional_child": affected[0],
                       "conditional_root_theorem": ns+".conditional_exact",
                       "proof_kind": "conditional-on-exact-literal-weighted-bound"})
    (out/f"d1{index:02d}-generation.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report),flush=True)

def main():
    p=argparse.ArgumentParser(__doc__)
    for arg in ("census","far","ngram","structured","out"):
        p.add_argument("--"+arg,type=Path,required=True)
    p.add_argument("--target",default="all")
    p.add_argument("--small",type=int,default=280)
    p.add_argument("--shard",type=int,default=3000)
    a=p.parse_args()
    assert 0 < a.small <= a.shard
    got,evidence=load(a.census,a.far,a.ngram,a.structured)
    generate_cover(got,evidence,a.out,a.target,a.small,a.shard)

if __name__=="__main__":
    main()
