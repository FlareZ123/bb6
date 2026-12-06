#!/usr/bin/env python3
"""Generate an untrusted, straight-line Lean proof of the exact 990 trace.
No native_decide, unsafe axiom, or reliance on the discovery simulator.
Every node has a universally quantified two-tail Trace theorem."""
from pathlib import Path
from collections import namedtuple
import subprocess, tempfile
D=Path(__file__).resolve().parent
M=namedtuple('M','mi mo li lo ri ro le re cost')
def leafmacro(a,n,g):
    if a==0:return M(-1,0,(),(),(),(),False,False,1)
    if a==1:return M(n,n+1,(),(),(0,),(),False,False,1)
    if a==2:return M(n,n+3,(),(),(1,g+1),(g,),False,False,3)
    if a==3:return M(n,n+3,(),(),(1,),(),False,True,3)
    if a==4:return M(n,-1,(),(0,0,n+1),(2,g+1),(g,),False,False,3)
    if a==5:return M(n,-1,(),(0,0,n+1),(2,),(),False,True,3)
    if a==6:return M(n,-1,(),(n+1,),(2,0,g),(0,g+1),False,False,5)
    if a==7:return M(n,-1,(),(n+1,),(2,0),(0,),False,True,5)
    if a==8:return M(0,-1,(),(),(g+3,),(0,1,g),False,False,7)
    if a==9:return M(0,-1,(),(),(),(0,1),False,True,7)
    if a==10:return M(n,-2,(),(),(g+3,),(n,1,g),False,False,n+8)
    if a==11:return M(n,-2,(),(),(),(n,1),False,True,n+8)
    if a==12:return M(-2,-1,(0,),(),(),(0,),False,False,0)
    if a==13:return M(-2,-1,(),(),(),(0,),True,False,0)
    if a==14:return M(-2,-2,(n,),(),(),(n,),False,False,n+1)
    raise ValueError(a)
def sidecomp(a,b,e,c,d,f):
    if len(b)<=len(c):
        assert c[:len(b)]==b
        z=c[len(b):]
        assert not(e and z)
        return a+z,d,e or f,z,()
    assert b[:len(c)]==c
    z=b[len(c):]
    assert not(f and z)
    return a,d+z,e or f,(),z
def compose(A,B):
    assert A.mo==B.mi
    li,lo,le,al,bl=sidecomp(A.li,A.lo,A.le,B.li,B.lo,B.le)
    ri,ro,re,ar,br=sidecomp(A.ri,A.ro,A.re,B.ri,B.ro,B.re)
    return M(A.mi,B.mo,li,lo,ri,ro,le,re,A.cost+B.cost),(al,ar,bl,br)
with tempfile.TemporaryDirectory() as td:
    exe=Path(td)/'replay990'
    subprocess.run(['g++','-O3','-std=c++17',str(D/'discover_990_trace.cpp'),'-o',str(exe)],check=True)
    data=subprocess.check_output([str(exe)],text=True)
macs=[];proofs=[]
for ln in data.splitlines():
    p=ln.split()
    if p[0]=='bad':
        assert list(map(int,p[1:]))==[48672584,136333196,9]
    elif p[0]=='leaf':
        i,a,n,g=map(int,p[1:]);assert i==len(macs)
        macs.append(leafmacro(a,n,g));proofs.append(('leaf',a,n,g))
    elif p[0]=='join':
        i,a,b=map(int,p[1:]);assert i==len(macs)
        m,c=compose(macs[a],macs[b]);macs.append(m);proofs.append(('join',a,b,c))
    elif p[0]=='root':root=int(p[1])
    else:raise ValueError(ln)
m=macs[root]
assert root==6183 and m.cost==136333184 and m.mi==-1 and m.mo==9
assert m.li==() and m.ri==(0,1,1) and m.le and m.re
assert m.ro==(1,0,2,5,1,6,1)
def wl(w):
    if not w:return '[]'
    if len(w)<=20:return '['+','.join(map(str,w))+']'
    chunks=[];i=0;buf=[]
    def flush():
        if buf:chunks.append('['+','.join(map(str,buf))+']');buf.clear()
    while i<len(w):
        best=(0,0)
        for k in range(1,min(9,(len(w)-i)//3+1)):
            p=w[i:i+k];j=i+k
            while j+k<=len(w) and w[j:j+k]==p:j+=k
            if (j-i)>=3*k and (j-i-k)>best[0]-best[1]:best=(j-i,k)
        n,k=best
        if n>=12:
            flush();pat=wl(w[i:i+k])
            chunks.append(f'(List.replicate {n//k} {w[i]})' if k==1 else f'(List.flatten (List.replicate {n//k} {pat}))')
            i+=n
        else:buf.append(w[i]);i+=1
    flush()
    return ' ++ '.join(chunks)
wordnames={};worddefs=[]
def word(w):
    if len(w)<=12:return wl(w)
    if w not in wordnames:
        nm=f'w{len(wordnames)}';wordnames[w]=nm
        worddefs.append(f'abbrev {nm} : List Nat := {wl(w)}')
    return wordnames[w]
def ctx(w,tail):
    if not w:return tail
    if tail=='[]':return word(w)
    return f'({word(w)} ++ {tail})'
def cfg(m,l,r):
    return f'(.e {l} {r})' if m==-1 else f'(.p {l} {r})' if m==-2 else f'(.s {l} {m} {r})'
def genline(i):
    m=macs[i];p=proofs[i];L='[]' if m.le else 'L';R='[]' if m.re else 'R'
    args=' '.join(s for s in ('L','R') if s in (L,R))
    decl=f'theorem m{i}'+(f' ({args} : List Nat)' if args else '')+f' : Trace {cfg(m.mi,ctx(m.li,L),ctx(m.ri,R))} {m.cost} {cfg(m.mo,ctx(m.lo,L),ctx(m.ro,R))} := '
    if p[0]=='leaf':
        _,a,n,g=p
        rules=[f'begin {L} {R}',f'one {L} {n} {R}',f'packet {L} {n} {g} {R}',f'packetEnd {L} {n}',f'capOneZero {L} {n} {g} {R}',f'capOneZeroEnd {L} {n}',f'capOneOne {L} {n} {g} {R}',f'capOneOneEnd {L} {n}',f'capZero0 {L} {g} {R}',f'capZero0End {L}',f'capZeroPos {L} {n-1} {g} {R}',f'capZeroPosEnd {L} {n-1}',f'popZero {L} {R}',f'popBlank {R}',f'popRun {L} {n-1} {R}']
        return decl+f'Trace.edge (Edge.{rules[a]})'
    _,a,b,(al,ar,bl,br)=p
    def app(j,l,r):
        q=macs[j];args=[ctx(l,L)] if not q.le else []
        if not q.re:args.append(ctx(r,R))
        return f'(m{j}'+(' '+' '.join(args) if args else '')+')'
    return decl+f'by\n  refine Trace.joinCast {app(a,al,ar)} {app(b,bl,br)} ?_ ?_ ?_ ?_ <;> rfl'
lines=[genline(i) for i in range(len(macs))]
last=word(macs[root].lo)
header='import Raw55OLF990ReplayCore\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace BB6.Agent9OLF990Gap\n'
footer=f'\ndef finalLeft : List Nat := {last}\ntheorem exact_trace : Trace seed 136333184 (.s finalLeft 9 [1,0,2,5,1,6,1]) := m{root}\nend BB6.Agent9OLF990Gap\n'
(D/'Raw55OLF990ReplayGenerated.lean').write_text(header+'\n'.join(worddefs)+'\n'+'\n'.join(lines)+footer)
print(f'generated {len(macs)} proof nodes, {len(worddefs)} word definitions')
