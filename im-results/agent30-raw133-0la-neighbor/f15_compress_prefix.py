#!/usr/bin/env python3
"""Untrusted synthesis of compressed exact zipper prefixes for F15 S19S10.
Every emitted local sweep, frame match, step count and endpoint is checked
by CompressedTrace.lean and the kernel. No simulation claim is trusted.
"""
import sys
from pathlib import Path

BASE=[(1,1,1),(0,0,5),(1,1,2),None,(0,1,3),(1,1,4),(1,0,4),(0,1,4),(0,0,0),(1,1,1),None,(1,0,3)]
CASES=[(3,83342,79),(4,73228,73),(20,63114,67)]
GROUP=24
NS="BB6.Agent10Raw133F15X22"
OPEN="""namespace BB6.Agent10Raw133F15X22
open BB6Coverage BB6.Agent13BlankDelay
open BB6.Agent47WeightedHalt BB6.Agent19HardRoot BB6Coverage.Agent50Zipper BB6Coverage.Agent31Pump BB6Coverage.Agent10ZipAudit BB6Coverage.Agent10CompressedTrace
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""
def bits(xs):return '['+','.join('true' if x else 'false' for x in xs)+']'
def zstr(q,h,l,r):return f'⟨{q},({h}),{bits(l)},{bits(r)}⟩'
def fulltrace(i,limit):
    tab=BASE.copy();tab[3]=(i//12,(i//6)%2,i%6)
    q,h,l,r=0,0,b'',b'';out=[(q,h,l,r)];sig=bytearray()
    for _ in range(limit):
        b=l[0] if l else 0;sig.append(2*q+b)
        w,rr,q=tab[2*q+b]
        if rr: h+=1;l=bytes([r[0] if r else 0,w])+l[1:];r=r[1:]
        else: h-=1;l=l[1:];r=bytes([w])+r
        out.append((q,h,l,r))
    return tab,out,bytes(sig)
def window_run(tab,q,l,r,k):
    h=0
    for _ in range(k):
        if not l:return None
        mv=tab[2*q+l[0]]
        if mv is None:return None
        w,rr,q=mv
        if rr:
            if not r:return None
            h+=1;l=bytes([r[0],w])+l[1:];r=r[1:]
        else:h-=1;l=l[1:];r=bytes([w])+r
    return q,h,l,r
def compressor(i,e,maxk=48):
    tab,tr,sig=fulltrace(i,e)
    cmds=[];t=0;raw=0
    while t<e:
        q,h,l,r=tr[t];best=None
        for k in range(1,min(maxk,(e-t)//2)+1):
            if sig[t:t+k]!=sig[t+k:t+2*k]:continue
            q1,h1,_,_=tr[t+k];d=h1-h
            if not d or q1!=q:continue
            hs=[tr[j][1]-h for j in range(t,t+k+1)]
            a=max(1,1-min(hs));b=max(hs)
            if d<0 and hs[-1]==min(hs):a=max(1,a-1)
            if a>len(l) or b>len(r):continue
            for aa in range(a,min(a+3,len(l)+1)):
                for bb in range(b,min(b+3,len(r)+1)):
                    z=window_run(tab,q,l[:aa],r[:bb],k)
                    if z is None:continue
                    qq,dd,ll,rr=z
                    if qq!=q or dd!=d:continue
                    if d>0:
                        lp=l[:aa];rp=rr
                        if not ll.startswith(lp) or not r[:bb].startswith(rp):continue
                        I=r[len(rp):bb];O=ll[len(lp):]
                        if len(I)!=d or len(O)!=d:continue
                        n=0;tail=r[len(rp):]
                        while tail.startswith(I):n+=1;tail=tail[d:]
                        n=min(n,(e-t)//k)
                        zf=(q,h+n*d,lp+O*n+l[aa:],rp+r[len(rp)+n*d:])
                    else:
                        lp=ll;rp=r[:bb]
                        if not l[:aa].startswith(lp) or not rr.startswith(rp):continue
                        I=l[len(lp):aa];O=rr[len(rp):]
                        if len(I)!=-d or len(O)!=-d:continue
                        n=0;tail=l[len(lp):]
                        while tail.startswith(I):n+=1;tail=tail[-d:]
                        n=min(n,(e-t)//k)
                        zf=(q,h+n*d,lp+l[len(lp)+n*(-d):],rp+O*n+r[bb:])
                    if n>=2 and tr[t+n*k]==zf and (best is None or k*n-k>best[0]):
                        best=(k*n-k,(k,n,q,d,lp,rp,I,O),n*k)
        if best and best[0]>=4:
            if raw:cmds.append(('raw',raw));raw=0
            cmds.append(('sweep',)+best[1]);t+=best[2]
        else:
            raw+=1;t+=1
            if raw>=64:cmds.append(('raw',raw));raw=0
    if raw:cmds.append(('raw',raw))
    return cmds,tr

def lean_cmd(c):
    if c[0]=='raw':return f'.raw {c[1]}'
    _,k,n,q,d,lp,rp,I,O=c
    return f'.sweep ⟨{str(d>0).lower()},{k},{n},{q},({d}),{bits(lp)},{bits(rp)},{bits(I)},{bits(O)}⟩'
def cost(c):return c[1] if c[0]=='raw' else c[1]*c[2]

def emit(directory,i,e,k):
    cmds,tr=compressor(i,e)
    name='long'+str(i);w,rr,n=i//12,(i//6)%2,i%6
    prefix=[f'def {name}Table : PartialMachine := refine (refine (refine (child ⟨true,true,4⟩) (4,true) (some ⟨true,true,1⟩)) (3,true) (some ⟨false,true,4⟩)) (1,true) (some ⟨{str(bool(w)).lower()},{str(bool(rr)).lower()},{n}⟩)',
            f'def {name}Z0 : Z := start',
            f'theorem {name}P0 : zrun {name}Table 0 start = some {name}Z0 := rfl']
    pos=0;prev=None
    for j in range(0,len(cmds),GROUP):
        cc=cmds[j:j+GROUP];last=pos;pos+=sum(map(cost,cc))
        root=f'F15Long{i}Part{j//GROUP:02d}'
        lines=['import '+prev] if prev else ['import Raw133A10F15X22Base','import CompressedTrace']
        lines.append(OPEN)
        if not prev:lines.extend(prefix)
        lines += [f'def {name}Cmd{pos} : List Command := [{", ".join(map(lean_cmd,cc))}]',
                  f'def {name}Z{pos} : Z := {zstr(*tr[pos])}',
                  f'theorem {name}C{pos} : zrun {name}Table {pos-last} {name}Z{last} = some {name}Z{pos} := by',
                  f'  exact execute_sound_at {name}Table {name}Cmd{pos} {pos-last} {name}Z{last} {name}Z{pos} (by decide +kernel) (by decide +kernel)',
                  f'theorem {name}P{pos} : zrun {name}Table {pos} start = some {name}Z{pos} := by exact join_at {name}Table start {name}Z{last} {name}Z{pos} {last} {pos-last} {pos} (by decide) {name}P{last} {name}C{pos}']
        if j+GROUP>=len(cmds):
            assert pos==e and tr[-1][:2]==(3,242)
            lines += [f'theorem {name}Safe (m : Machine) (hm : compatible {name}Table m) : WeightedBound 1000000 m := by',
                      f'  apply weighted_never 1000000 m',
                      f'  apply zipCycle_sound {name}Table {e} {k} true 242 (by decide) _ m hm',
                      f'  unfold zipCycle',f'  rw [{name}P{e}]','  decide +kernel',f'#print axioms {name}Safe']
        lines += ['end '+NS,'']
        (directory/(root+'.lean')).write_text('\n'.join(lines))
        prev=root
    print("COMPRESSED",i,e,len(cmds),sum(c[1] for c in cmds if c[0]=='raw'),prev,flush=True)
    return prev

def rewrite(part):
    s=part.read_text();imports=[]
    for i,e,k in CASES:
        root=emit(part.parent,i,e,k)
        imports.append('import '+root)
        old=f'.closed (.cycle {e} {k} true (242))'
        assert s.count(old)==1
        s=s.replace(old,f'.bounded long{i}Table 1000000 long{i}Safe')
    part.write_text('\n'.join(imports)+'\n'+s)
    return imports
if __name__=="__main__":
    rewrite(Path(sys.argv[1]))
