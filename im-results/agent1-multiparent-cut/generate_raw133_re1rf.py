#!/usr/bin/env python3
"""Generate the exact Raw133 E0=0RE/E1=1RF run-block Lean certificate."""
from pathlib import Path
import argparse
import runpy

def emit_lean(g, out):
    """Emit checked Lean graph, replay keys and chunked closure checks."""
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    edges = [[sorted((t,s) for t,s in g.edges[d][i] if t is not None)
              for i in range(len(g.desc[d]))] for d in range(2)]
    pushes = [[[] for _ in e] for e in edges]
    for d,e in enumerate(edges):
        for i,es in enumerate(e):
            for t,s in es: pushes[d][s].append((t,i))
        for es in pushes[d]:
            es.sort()
            assert len({t for t,_ in es}) == len(es)

    def lean(x):
        if isinstance(x,bool): return str(x).lower()
        if isinstance(x,tuple): return '('+','.join(map(lean,x))+')'
        if isinstance(x,list): return '['+','.join(map(lean,x))+']'
        return str(x)
    def arr(xs): return '#[\n  '+',\n  '.join(map(lean,xs))+'\n]'

    traces=set()
    groups=[]
    group=[]
    cost=0
    total=0
    live=[[] for _ in edges[0]]
    for i,j in sorted(g.live):
        live[i].append(j)
        n=0
        for m,lt,r,rt in g.cases(i,j,False):
            l=[] if i==0 else [m]
            traces.add((tuple(l),r,lt==0,rt==0))
            n+=1
        if group and cost+n>250:
            groups.append(group);group=[];cost=0
        group.append((i,j));cost+=n;total+=n
    if group:groups.append(group)
    # Keep exact expected census as a reproducibility guard; Lean rechecks it.
    assert (len(g.live),len(edges[0]),len(edges[1]),total,len(traces)) == (1513,19,625,22673,106)
    def trace_value(key):
        l,r,lc,rc=key
        return (list(l),list(r),lc,rc)
    opts='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    ns='namespace BB6.Agent17RE1RFProof\n'
    end='end BB6.Agent17RE1RFProof\n'
    op='open BB6.Agent17RE1RF\n'
    graph_src=['⟨'+arr(edges[d])+',\n'+arr(pushes[d])+'⟩' for d in range(2)]
    data='import Raw133RE1RFRunBlock\n'+opts+ns+op
    data+='def cert : Cert := ⟨'+',\n'.join(graph_src+[arr(live),'[\n  '+',\n  '.join(lean(trace_value(t)) for t in sorted(traces))+'\n]'])+'⟩\n'+end
    stem='Raw133RE1RF'
    (out/(stem+'Data.lean')).write_text(data)
    base='import '+stem+'Data\n'+opts+ns+op
    (out/(stem+'Trace.lean')).write_text(base+'theorem traces_checked : cert.traces.all traceCheck = true := by decide +kernel\n#print axioms traces_checked\n'+end)
    for i,grp in enumerate(groups):
        (out/(stem+f'Group{i:03}.lean')).write_text(base+f'def group{i} : List (Nat × Nat) := {lean(grp)}\ntheorem checked{i} : group{i}.all cert.pairCheck = true := by decide +kernel\n'+end)
    proof='import '+stem+'Trace\n'+''.join('import '+stem+f'Group{i:03}\n' for i in range(len(groups)))+opts+ns+op
    proof+='theorem roster : cert.pairs = '+' ++ '.join(f'group{i}' for i in range(len(groups)))+' := by decide +kernel\n'
    proof+='theorem checked : cert.check = true := by\n  have h0 : cert.member 0 0 = true := by decide +kernel\n  rw [Cert.check,h0,traces_checked,roster]\n  simp only [List.all_append,'+','.join(f'checked{i}' for i in range(len(groups)))+',Bool.true_and]\n'
    proof+='open BB6Coverage BB6.Agent13BlankDelay\n'
    proof+='theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := cert.sound checked m hm\n#print axioms never\n'+end
    (out/(stem+'Proof.lean')).write_text(proof)
    print("Lean groups",len(groups),"cases",total,"replays",len(traces))

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out",type=Path)
    args = parser.parse_args()
    discovery = runpy.run_path(str(Path(__file__).resolve().parent.parent/"agent17-raw133-e0re"/"e1_1rf_runblock.py"))
    g = discovery["Graph"]()
    g.run()
    print("audited",g.audit())
    emit_lean(g,args.out)
