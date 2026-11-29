#!/usr/bin/env python3
"""Exact trace certificate for 1RC late leaf 23125. The Python trace is only
a witness generator; Lean checks every packed endpoint and primitive cost."""
from pathlib import Path
import sys

TABLE='1RB0RC_1RC---_0RD1RF_1LD1LE_1RC0LE_1RC1RA'
T=246741
p=[None if x=='---' else (x[0],x[1]=='R',ord(x[2])-65)
   for s in TABLE.split('_') for x in (s[:3],s[3:])]
def step(q,l,r):
    m=p[2*q+int((l or '0')[0])]
    assert m is not None
    w,d,q=m
    return (q,(r or '0')[0]+w+l[1:],r[1:]) if d else (q,l[1:],w+r)

def reps(s,w):
    n=0
    while s.startswith(w):
        n+=1
        s=s[len(w):]
    return n,s

def trace():
    q,l,r=0,'',''
    t=0
    acts=[]
    while t<T:
        start=q,l,r
        kind='raw'
        n=k=1
        if q==2 and l.startswith('01') and r.startswith('0'):
            n,x=reps(l[2:],'1110')
            if n:
                kind,k='left',8*n
                q,l,r=2,'01'+x,'0'+'0111'*n+r[1:]
        if kind=='raw' and q==2 and l.startswith('1'):
            n,x=reps(r,'1101')
            if n:
                kind,k='right4',6*n
                q,l,r=2,'1'+'1011'*n+l[1:],x
            else:
                n,x=reps(r,'111')
                if n:
                    kind,k='right3',3*n
                    q,l,r=2,'1'+'011'*n+l[1:],x
        if kind=='raw' and q==4:
            n,x=reps(l,'1')
            if n:
                kind,k='erase',n
                q,l,r=4,x,'0'*n+r
        if kind=='raw' and q==3:
            n,x=reps(l,'0')
            if n:
                kind,k='fill',n
                q,l,r=3,x,'1'*n+r
        if kind=='raw':
            n=k=1
            q,l,r=step(q,l,r)
        end=q,l,r
        if kind=='raw' and acts and acts[-1][0]=='raw':
            old=acts[-1]
            acts[-1]=('raw',old[1]+1,old[2],end,old[-1]+1)
        else:
            acts.append((kind,n,start,end,k))
        t+=k
    assert t==T and q==1 and l.startswith('1') and p[3] is None
    assert len(acts)==8091
    return acts

def enc(w): return int('1'+w[::-1],2)
def conf(z):
    q,l,r=z
    return f'⟨{q},{enc(l)},{enc(r)}⟩'
def cmd(a):
    return f'.raw {a[1]}' if a[0]=='raw' else f'.sweep .{a[0]} {a[1]}'

HEADER='''set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent11Raw56.LE1RC23125
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent11Raw56.Packed
'''
FOOT='end BB6.Agent11Raw56.LE1RC23125\n'
JOIN='''theorem pjoinExact (p : PartialMachine) (n k t : Nat) (a b b' c : PZ)
    (ht : n+k=t) (hb : b=b') (h : prun p n a = some b) (g : prun p k b'=some c) : prun p t a = some c := by
  subst t; subst b'; exact pjoin h g
'''
def main():
    out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
    acts=trace()
    names=[];runs=[];t=0
    for i in range(0,len(acts),100):
        j=i//100+1
        chunk=acts[i:i+100]
        name=f'Raw56LE23125Shard{j:03d}'
        names.append(name)
        dt=sum(a[-1] for a in chunk)
        t0=t
        t+=dt
        lines=[f'import Raw56LE23125Replay',HEADER,f'namespace Shard{j}',
               f'def start : PZ := {conf(chunk[0][2])}',
               f'def finish : PZ := {conf(chunk[-1][3])}',
               'def cmds : List Cmd := ['+','.join(map(cmd,chunk))+']',
               f'theorem checked : prun p {dt} start = some finish := replay_packed cmds start {dt} finish (by decide +kernel) (by decide +kernel) (by decide +kernel)',
               f'end Shard{j}',FOOT]
        (out/(name+'.lean')).write_text('\n'.join(lines))
        rhs=f'Shard{j}.checked' if j==1 else f'pjoinExact p {t0} {dt} {t} c0 Shard{j-1}.finish Shard{j}.start Shard{j}.finish (by decide) rfl run{j-1} Shard{j}.checked'
        runs.append(f'theorem run{j} : prun p {t} c0 = some Shard{j}.finish := {rhs}')
    assert t==T and j==81
    final='''theorem query_of_packed (n : Nat) (y : PZ) (s : Slot)
    (h : prun p n (pack ⟨0,[],[]⟩) = some y)
    (hs : (y.q,head y.l) = s) : ∃ z, run0 p n ⟨0,[],[]⟩ = some z ∧ (z.q,z.l.headD false) = s := by
  rw [pack_run] at h
  cases he : run0 p n ⟨0,[],[]⟩ with
  | none => simp [he] at h
  | some z =>
    have hp : pack z = y := by simpa [he] using h
    refine ⟨z,rfl,?_⟩
    rw [← hp] at hs
    simpa only [pack,head_enc] using hs

theorem exactRun : ∃ z, run0 p 246741 ⟨0,[],[]⟩ = some z ∧ (z.q,z.l.headD false) = (1,true) :=
  query_of_packed 246741 Shard81.finish (1,true) run81 (by decide +kernel)
#print axioms exactRun
'''
    (out/'Raw56LE23125Trace.lean').write_text('\n'.join(['import '+n for n in names]+[HEADER,'def c0 : PZ := ⟨0,1,1⟩',JOIN]+runs+[final,FOOT]))
    print('SHARDS',len(names),'COMMANDS',len(acts),'PRIMITIVE STEPS',t)

if __name__=='__main__':
    main()
