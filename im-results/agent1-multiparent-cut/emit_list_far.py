#!/usr/bin/env python3
"""Generate a bounded Lean leaf from an untrusted finite FAR certificate.

Split checking by control slot and groups of 8 left stack states. The Lean
proof uses original TwoSidedAutomata stack semantics and proves NeverHalts.
"""
from collections import defaultdict
from pathlib import Path
import sys


def emit(out, module, table_source, row, cert, bound):
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    ns = f'BB6Generated.{module}'
    opts = 'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    def write(name, imports, body):
        (out / (name + '.lean')).write_text(''.join(f'import {i}\n' for i in imports) + opts + f'namespace {ns}\n' + body + f'end {ns}\n')
    def arr(xs): return '#[' + ', '.join(xs) + ']'
    def boolean(b): return 'true' if b else 'false'
    def stack(d):
        edges = arr('[' + ', '.join(f'({boolean(b)}, {i})' for b,i in row) + ']' for row in cert['edges'][d])
        pushes = arr(f'({a}, {b})' for a,b in cert['pushes'][d])
        return f'⟨{edges}, {pushes}⟩'
    rows = defaultdict(set)
    for q,a,l,r in cert['seen']:
        rows[2*q+a,l].add(r)
    states=[]
    for s in range(12):
        last=max((l for ss,l in rows if ss==s),default=-1)
        states.append(arr('[' + ', '.join(map(str, sorted(rows[s,l]))) + ']' for l in range(last+1)))
    c='⟨'+stack(0)+', '+stack(1)+', '+arr(states)+'⟩'
    N=(len(cert['edges'][0])+7)//8
    data=module+'Data'
    write(data,['ListRelationFAR'],'open BB6Coverage\n'+table_source('sourceTable',row)+f'def cert : BB6.Agent4Automata.ListRelation.Cert := {c}\n')
    open_ns='open BB6Coverage BB6.Agent4Automata.ListRelation\n'
    imports=[]
    for s in range(12):
        name=f'{module}Row{s:02}'
        imports.append(name)
        q,a=s//2,boolean(s%2)
        b=open_ns
        for j in range(N):
            b+=f'theorem slice{s:02}_{j:02} : sliceOK sourceTable cert {q} {a} {j} = true := by decide\n'
        b+=f'theorem row{s:02} (j : Fin {N}) : sliceOK sourceTable cert {q} {a} j.val = true := by\n'
        if N == 1:
            b+='  have hj : j = 0 := by omega\n  subst j\n  exact '+f'slice{s:02}_00\n'
        else:
            b+='  have hj : '+' ∨ '.join(f'j = {j}' for j in range(N))+' := by omega\n'
            b+='  rcases hj with '+'|'.join(['rfl']*N)+'\n'
            b+=''.join(f'  · exact slice{s:02}_{j:02}\n' for j in range(N))
        write(name,[data],b)
    body=open_ns+'open BB6.Agent13BlankDelay\n'
    body+='theorem checked : check sourceTable cert = true := by\n'
    body+=f'  apply check_of_slices (N := {N}) (by decide) (by decide)\n  intro q a j\n'
    body+='  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega\n'
    body+='  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl\n  all_goals cases a\n'
    body+=''.join(f'  · exact row{s:02} j\n' for s in range(12))
    body+=f'theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound {bound} m :=\n'
    body+=f'  weighted_never {bound} m (BB6.Agent4Automata.ListRelation.never sourceTable cert checked m hm)\n#print axioms safe\n'
    write(module,imports+['WeightedTNF'],body)


def main():
    from generate_late_state_far import decode, far, table_source, gs
    from far_trim import minimize
    from far_compress import valid
    out,module,table,bound = sys.argv[1:]
    row=decode(table)
    result=far(row,extra=True)
    if result is None:
        raise ValueError(f'no certificate for {table}')
    _,cert=result
    cert=minimize(row,cert,gs.cert)
    assert valid(row,cert)
    emit(out,module,table_source,row,cert,int(bound))

if __name__=='__main__':main()
