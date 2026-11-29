#!/usr/bin/env python3
"""Emit a kernel-checkable pump-entry proof from the compressed finite plan."""
import argparse,json
from pathlib import Path
from gen_anchor_gaps import bits,cfg,unpack,header,chain,write

NS='BB6.Agent50F344Finite'
BANK='BB6.Agent50HierBlock.SuffixGap'
HC='BB6.Agent50HierBlock.cfg'

def window_tails(g,s):
    q,h,w,Q,H,W,k=s;n=len(w);lo=g['lo']
    def tape(p):return {p['lo']+j for j,b in enumerate(p['bits']) if b=='1'}
    a,b=tape(g['before']),tape(g['after'])
    def window(t):return ''.join('1' if lo+j in t else '0' for j in range(n))
    outside=lambda t:{j for j in t if j<lo or j>=lo+n}
    assert window(a)==w and window(b)==W and outside(a)==outside(b)
    assert (g['before']['q'],g['before']['h'])==(q,lo+h)
    assert (g['after']['q'],g['after']['h'])==(Q,lo+H)
    assert k==g['end']-g['start']>0 and 0<=h<n and 0<=H<n
    left=[int(j in a) for j in range(lo-1,min(a|{lo})-1,-1)]
    right=[int(j in a) for j in range(lo+n,max(a|{lo+n-1})+1)]
    def trim(x):
        while x and x[-1]==0:x.pop()
        return x
    for p,z,head,word in [(g['before'],q,h,w),(g['after'],Q,H,W)]:
        u,v,r=unpack(p)
        assert z==u and trim(v)==trim([int(x) for x in word[:head+1][::-1]]+left)
        assert trim(r)==trim([int(x) for x in word[head+1:]]+right)
    return left,right

def gaps(plan,roots,out):
    summaries=plan['summaries'];assert len(summaries)==len(roots)
    widths=sorted({len(s[2]) for s in summaries});name='SuffixGapSummary';ns=NS+'.'+name
    lines=header(['AnchorPadding','HierBlock']+[f'HierSuffixGapW{n}' for n in widths],ns)
    lines.append('open BB6.Agent50HierBlock')
    for i,(s,r) in enumerate(zip(summaries,roots)):
        q,h,w,Q,H,W,k=s;n=len(w);assert r['width']==n
        lines.extend([f'def s{i} : Summary := ⟨⟨{q},{h+1},{int(w[::-1],2)}⟩,⟨{Q},{H+1},{int(W[::-1],2)}⟩,{k}⟩',
            f'theorem g{i} : Good table {n} s{i} := {BANK}.bankGood{n} {r["index"]} s{i} (by decide)'])
    write(out,name,ns,lines)
    intervals=[]
    for start in range(0,len(plan['gaps']),8):
        name=f'PumpEntryGapPart{start//8:03d}';lines=['import SuffixGapSummary','set_option maxRecDepth 100000','set_option maxHeartbeats 0',f'namespace {NS}','open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent7F344Controller']
        for i,g in enumerate(plan['gaps'][start:start+8],start):
            j=g['summary'];s=summaries[j];n=len(s[2]);L,R=window_tails(g,s)
            nm=f'PumpEntryGap{i:03d}';a=unpack(g['before']);b=unpack(g['after']);sa=f'SuffixGapSummary.s{j}'
            x=f'({HC} {n} {sa}.a L R)';y=f'({HC} {n} {sa}.b L R)'
            lines.extend([f'namespace {nm}',f'def input : Z0 := {cfg(a)}',f'def output : Z0 := {cfg(b)}',f'def L : List Bool := {bits(L)}',f'def R : List Bool := {bits(R)}',
                f'theorem raw : Exec {x} {y} := ⟨{s[-1]},by decide,SuffixGapSummary.g{j} L R⟩',
                'theorem reached : EqExec input output :=',f'  eqExec_padding (zeq_of_pad_eq {x} input rfl (by decide) (by decide))',f'    (zeq_of_pad_eq {y} output rfl (by decide) (by decide)) (exec_eq raw)',f'end {nm}'])
            intervals.append((g['start'],g['end'],name,nm,a,b))
        write(out,name,NS,lines)
    return intervals

def macros(plan,out):
    from gen_cropped_pump_macros import macro
    intervals=[];spans=[]
    for i,r in enumerate(plan["macros"]):
        a,b,span,full=macro(i,r,out);nm=f'PumpEntryMacro{i:03d}'
        intervals.append((r['start'],r['end'],nm,nm,a,b));spans.append((span,full))
    print('active macro blocks',sum(s for s,f in spans),'of',sum(f for s,f in spans),'max',max((s for s,f in spans),default=0))
    return intervals

def main():
    ap=argparse.ArgumentParser();ap.add_argument('plan',type=Path);ap.add_argument('roots',type=Path);ap.add_argument('out',type=Path);ap.add_argument('--gaps-only',action='store_true');a=ap.parse_args()
    p=json.loads(a.plan.read_text());r=json.loads(a.roots.read_text());a.out.mkdir(parents=True,exist_ok=True)
    intervals=gaps(p,r,a.out)
    if a.gaps_only:return
    intervals+=macros(p,a.out);intervals.sort()
    start,finish=unpack(p['start']),unpack(p['finish'])
    assert intervals[0][0]==0 and intervals[-1][1]==p['limit'] and intervals[0][4]==start and intervals[-1][5]==finish
    for x,y in zip(intervals,intervals[1:]):assert x[1]==y[0] and x[5]==y[4],(x[:4],y[:4])
    # Explicitly typed, bounded joins avoid the expensive implicit endpoint
    # unification of one giant nested term.
    parts=[]
    for i in range(0,len(intervals),16):
        v=intervals[i:i+16];nm=f'PumpEntryJoin{i//16:03d}'
        lines=header(list(dict.fromkeys(x[2] for x in v)),NS)
        for k in range(len(v)):
            if k==0:
                lines.append(f'theorem {nm}_0 : EqExec {v[0][3]}.input {v[0][3]}.output := {v[0][3]}.reached')
            else:
                lines.append(f'theorem {nm}_{k} : EqExec {v[0][3]}.input {v[k][3]}.output := eqExec_compose {nm}_{k-1} {v[k][3]}.reached')
        write(a.out,nm,NS,lines);parts.append((nm,f'{nm}_{len(v)-1}',v[0][3],v[-1][3]))
    lines=header([x[0] for x in parts],NS)
    for i,x in enumerate(parts):
        if i==0:
            lines.append(f'theorem compressedJoin0 : EqExec {x[2]}.input {x[3]}.output := {x[1]}')
        else:
            lines.append(f'theorem compressedJoin{i} : EqExec {parts[0][2]}.input {x[3]}.output := eqExec_compose compressedJoin{i-1} {x[1]}')
    lines.extend([f'def compressedEntryInput : Z0 := {cfg(start)}',f'def compressedEntryOutput : Z0 := {cfg(finish)}',
        f'theorem compressed_pump_entry_raw : EqExec compressedEntryInput compressedEntryOutput := compressedJoin{len(parts)-1}',
        '#print axioms compressed_pump_entry_raw'])
    write(a.out,'CompressedPumpEntryRoot',NS,lines)
    from gen_phase_prefixes import generate
    _,goal,_,_,_=generate(0,3,30698655160586,3,True)
    assert p['limit']==35699765 and finish[0]==1 and not any(finish[2]) and len(finish[1])>=153
    lines=header(['CompressedPumpEntryRoot','Phase3Calls','PumpWitness'],NS)+[
        f'def compressedPhase3Event (t : List Bool) : Z0 := {goal}',
        f'def compressedEntryTail : List Bool := {bits(finish[1][153:])}',
        'theorem compressed_pump_entry : EqExec (compressedPhase3Event Phase3.finalBits)',
        '    (pumpFamily 1 pumpWindow pumpWord compressedEntryTail 0) :=',
        '  eqExec_padding (zeq_of_pad_eq compressedEntryInput (compressedPhase3Event Phase3.finalBits) rfl (by decide) (by decide))',
        '    (zeq_of_pad_eq compressedEntryOutput (pumpFamily 1 pumpWindow pumpWord compressedEntryTail 0) rfl (by decide) (by decide)) compressed_pump_entry_raw',
        '#print axioms compressed_pump_entry']
    write(a.out,'CompressedPumpEntryInterface',NS,lines)
    print(f'Generated {len(intervals)} linked interval certificates.')
if __name__=='__main__':main()
