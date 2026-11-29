#!/usr/bin/env python3
"""Generate exact translated-cycle certificates using periodic word sweeps."""
import sys
from pathlib import Path
from gen_word_arrival import actions_for, lit


def generate(out,ns,i,e,k,r,b,B,p):
    assert p.count(24)==1 and k>0
    packed=sum(v<<(5*j) for j,v in enumerate(p));r=str(bool(r)).lower()
    actions,c=actions_for(p,(0,0,0,0),e)
    cycles,d=actions_for(p,c,k)
    print(ns,i,'entry',e,len(actions),'period',k,len(cycles),'raw',sum(n for a,n,_ in actions+cycles if a.startswith('.raw')),'end',d[3],flush=True)
    lines=['import D1WordWindow','set_option maxHeartbeats 0','set_option maxRecDepth 100000',
    'open BB6Coverage BB6.Agent13BlankDelay BB6.Agent50TNFPilot BB6.Agent31ThreeHole',
    'open BB6.Agent6D1Direct BB6.Agent6D1DirectTraceCycle BB6.Agent6D1PackedTable BB6.Agent6D1PackedTree',
    'open BB6.Agent6NormalizedPrefix BB6.Agent3PackedCycle BB6.Agent6D1TreeTools BB6.Agent10ZipAudit',
    'open BB6.Agent6D1WordSweep BB6.Agent6D1WordWindow',f'namespace {ns}.H{i}',f'def ctr : PartialMachine := FAR.fromCodes {p}',f'def packed : Nat := {packed}']
    def emit(actions,origin,prefix,window):
        t=0;prev=origin;proof=None
        fun=f'windowD packed {r} ({b})' if window else 'runD packed'
        ev=f'windowEval_sound packed {r} ({b})' if window else 'eval_sound packed'
        join=f'@window_join packed {{old}} {{n}} {r} ({b})' if window else '@join packed {old} {n}'
        for j in range(0,len(actions),16):
            group=actions[j:j+16];n=sum(x[1] for x in group);old=t;t+=n;c=f'{prefix}c{t}';a=f'{prefix}acts{t}';pr=f'{prefix}r{t}'
            lines.extend([f'def {c} : H := {lit(group[-1][2])}',f'def {a} : List Action := ['+', '.join(x[0] for x in group)+']',f'theorem {pr} : {fun} {n} {prev} = some {c} :=',f'  {ev} {a} {prev} {c} (by decide +kernel)'])
            if proof:
                acc=f'{prefix}a{t}';lines.append(f'theorem {acc} : {fun} {t} {origin} = some {c} := {join.format(old=old,n=n)} {origin} {prev} {c} {proof} {pr}');proof=acc
            else:proof=pr
            prev=c
        if proof is None:
            proof=f'{prefix}zero';lines.append(f'theorem {proof} : {fun} 0 {origin} = some {origin} := rfl')
        return prev,proof
    c,ep=emit(actions,'startH','e',False)
    d,kp=emit(cycles,c,'k',True)
    lines.extend([f'theorem cover : Cover (WeightedBound {B}) ctr :=',f'  cycle_cover {B} {p} packed 6 {e} {k} {r} ({b}) {c} {d} (by decide) (by decide) (by decide) (by decide) {ep} {kp} (by decide) (by decide +kernel)', '#print axioms cover',f'end {ns}.H{i}'])
    Path(out).write_text('\n'.join(lines)+'\n')

if __name__=='__main__':
    out,ns,i,e,k,r,b,B,table=sys.argv[1:];generate(out,ns,int(i),int(e),int(k),int(r),int(b),int(B),list(map(int,table.split(','))))
