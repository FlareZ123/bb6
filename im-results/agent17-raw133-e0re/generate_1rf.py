"""Emit kernel-checked certificate for Raw133 E0=0RE/E1=1RF growth leaf.
Uses exact inverse edges, no normalization of a zero token to empty.
All outputs are untrusted until the Lean closure and primitive replay checks pass.
"""
from functools import lru_cache
from pathlib import Path
import argparse
from e1_1rf_runblock import Graph, macro


class ExactGraph(Graph):
    def push(self, d, t, pre, discover):
        # Lean's Graph.putWord expects literal token preservation.
        assert not (d == 0 and t == 0 and pre == 0)
        return super().push(d, t, pre, discover)


def emit(out):
    out.mkdir(parents=True, exist_ok=True)
    g = ExactGraph()
    g.run()
    assert g.audit() == (22673,106,55)
    seen = sorted(g.live)
    edges = [[sorted((x,t) for x,t in es[i] if x is not None)
              for i in range(len(g.desc[d]))] for d,es in enumerate(g.edges)]
    pushes = [[[] for _ in e] for e in edges]
    for d,e in enumerate(edges):
        for i,es in enumerate(e):
            for x,t in es: pushes[d][t].append((x,i))
        for es in pushes[d]:
            es.sort()
            assert len({x for x,_ in es}) == len(es)
    @lru_cache(None)
    def prefixes(d,i,n):
        if i == 0 or n == 0: return [((),i,i==0)]
        return [((x,)+w,j,c) for x,t in edges[d][i]
                for w,j,c in prefixes(d,t,n-1)]
    traces=set();groups=[];group=[];weight=0;cases=0
    for i,j in seen:
        d=2 if edges[1][j] and edges[1][j][0][0][0] in (2,3) else 1
        lp,rp=prefixes(0,i,1),prefixes(1,j,d)
        n=len(lp)*len(rp)
        if group and weight+n>250:
            groups.append(group);group=[];weight=0
        group.append((i,j));weight+=n;cases+=n
        for l,lt,lc in lp:
            for r,rt,rc in rp:
                lo,ro,_=macro(l[0] if l else 0,r)
                assert (g.prepend(0,lo,lt,False),g.prepend(1,ro,rt,False)) in g.live
                traces.add((l,r,lc,rc))
    if group:groups.append(group)
    traces=sorted(traces)
    assert (len(seen),list(map(len,edges)),cases,len(traces)) == (1513,[19,625],22673,106)
    def lean(x):
        if isinstance(x,bool):return str(x).lower()
        if isinstance(x,tuple):return '('+','.join(map(lean,x))+')'
        if isinstance(x,list):return '['+','.join(map(lean,x))+']'
        return str(x)
    def array(xs):return '#[\n  '+',\n  '.join(map(lean,xs))+'\n]'
    live=[[] for _ in edges[0]]
    for i,j in seen:live[i].append(j)
    opts='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    ns='namespace BB6.Agent17E0RE1RFProof\n'
    end='end BB6.Agent17E0RE1RFProof\n'
    opens='open BB6.Agent17RunBlock BB6.Agent17RunBlockGeneral BB6.Agent17E0RE1RF\n'
    graphs=['⟨'+array(edges[d])+',\n'+array(pushes[d])+'⟩' for d in range(2)]
    trace_values=[(list(l),list(r),lc,rc) for l,r,lc,rc in traces]
    data='import Raw133E0RE1RFRunBlock\n'+opts+ns+opens
    data+='def cert : Cert := ⟨'+',\n'.join(graphs+[array(live),'[\n  '+',\n  '.join(map(lean,trace_values))+'\n]'])+'⟩\n'+end
    (out/'Raw133E0RE1RFData.lean').write_text(data)
    base='import Raw133E0RE1RFData\n'+opts+ns+opens
    (out/'Raw133E0RE1RFTrace.lean').write_text(base+'theorem traces_checked : cert.traces.all (BB6.Agent17RunBlockGeneral.traceCheck spec) = true := by decide +kernel\n#print axioms traces_checked\n'+end)
    for i,group in enumerate(groups):
        (out/f'Raw133E0RE1RFGroup{i:03}.lean').write_text(base+f'def group{i} : List (Nat × Nat) := {lean(group)}\ntheorem checked{i} : group{i}.all (BB6.Agent17RunBlockGeneral.pairCheck spec cert) = true := by decide +kernel\n'+end)
    main='import Raw133E0RE1RFTrace\n'+''.join(f'import Raw133E0RE1RFGroup{i:03}\n' for i in range(len(groups)))+opts+ns+opens
    main+='theorem roster : cert.pairs = '+' ++ '.join(f'group{i}' for i in range(len(groups)))+' := by decide +kernel\n\n'
    main+='theorem checked : BB6.Agent17RunBlockGeneral.check spec cert = true := by\n  have h0 : cert.member 0 0 = true := by decide +kernel\n  rw [BB6.Agent17RunBlockGeneral.check,h0,traces_checked,roster]\n  simp only [List.all_append,'+','.join(f'checked{i}' for i in range(len(groups)))+',Bool.true_and]\n\n'
    main+='open BB6Coverage BB6.Agent13BlankDelay\n\ntheorem never (m : Machine) (hm : compatible machine m) : NeverHalts m := BB6.Agent17RunBlockGeneral.sound spec cert checked m hm\ntheorem safe (m : Machine) (hm : compatible machine m) : WeightedBound 5000 m := weighted_never 5000 m (never m hm)\n#print axioms never\n#print axioms safe\n'+end
    (out/'Raw133E0RE1RFProof.lean').write_text(main)
    print(f'Emitted {len(groups)} groups, {cases} prefix cases, {len(traces)} distinct replay cases')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out',type=Path)
    emit(parser.parse_args().out)
