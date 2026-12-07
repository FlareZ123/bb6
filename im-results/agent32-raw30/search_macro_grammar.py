"""Grammar-seeded framed macro-FAR, exact blank-zero root mandatory.

This deliberately searches only the remaining Raw30 C1=1RE E0=1LA rows.
The learned regular languages are seed partitions, not claimed invariants.
All positive results must satisfy the existing exact MacroFAR checker.
"""
import argparse, itertools, json, time, sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'agent32-macro-far'))
from macrofar import check
from emit_source import emit
M={39:'1RB0LD_1RC1LF_0RD1RE_1LB0RE_1LA1RC_---0LA',
40:'1RB0LD_1RC0LD_0RD1RE_1LB1LF_1LA---_1RF0RA',
60:'1RB1LE_1RC0RB_0RD1RE_1LB0RF_1LA0LE_---1RA'}
TOK={
39:[('1','00','01'),('1','00','100'),('1','11','100'),('1','01','001'),('0','1','100'),('1','0','11','100'),('1','010','0010'),('0','11','111','100')],
40:[('1','010','0010'),('1','01','001'),('1','10','100'),('1','01'),('1','001','011'),('1','0','1100'),('1','01','011','001'),('1','0010'),('1','010'),('1','010','0010','01100'),('1','01','001','01100'),('1','0','11','00'),('1','10','100','1100'),('01','001','01100'),('10','100','1100')],
60:[('0','11'),('0','11','1111'),('11','011','0011','000011'),('0','011','0011','000011'),('0','11','01111'),('1','0','11'),('01','001','0001','011'),('1','00','01'),('1','0','001'),('0','11','011','0011','000011')]}
def fixed_root(D):
    i=0; seen=set()
    while D[2*i]!=i:
        if i in seen: return None
        seen.add(i);i=D[2*i]
    states=[i]; idx={i:0}; F=[]
    for x in states:
        for b in (0,1):
            w=D[2*x+b]
            if w not in idx:idx[w]=len(states);states.append(w)
            F.append(idx[w])
    assert F[0]==0
    return F
def grammar(tokens):
    tr=[{0:{0}},{}]
    for s in tokens:
        u=1
        for i,b in enumerate(s[::-1]):
            v=1 if i==len(s)-1 else len(tr)
            if v==len(tr):tr.append({})
            tr[u].setdefault(int(b),set()).add(v);u=v
    start=frozenset((0,1));states=[start];ix={start:0};D=[]
    for st in states:
        for b in (0,1):
            w=frozenset(y for x in st for y in tr[x].get(b,set()))
            if 0 in w:w=w|{1}
            if w not in ix:ix[w]=len(states);states.append(w)
            D.append(ix[w])
    return fixed_root(D)
def suffix(k):return [(2*i+b)%(1<<k) for i in range(1<<k) for b in (0,1)]
def product(D,E):
    st=[(0,0)];ix={st[0]:0};F=[]
    for a,b in st:
        for t in (0,1):
            w=(D[2*a+t],E[2*b+t])
            if w not in ix:ix[w]=len(st);st.append(w)
            F.append(ix[w])
        if len(st)>35:return None
    assert F[0]==0
    return F
def pool(row):
    grammars=[grammar(t) for t in TOK[row]]
    base=grammars+[suffix(k) for k in range(1,5)]
    out=[];seen=set()
    for D in base+[product(D,E) for i,D in enumerate(base) for E in base[:i]]:
        if D is None or len(D)>70 or tuple(D) in seen:continue
        assert D[0]==0
        seen.add(tuple(D));out.append(D)
    return sorted(out,key=len)
def main():
    a=argparse.ArgumentParser()
    a.add_argument('row',type=int);a.add_argument('out',type=Path);a.add_argument('--seconds',type=int,default=540)
    args=a.parse_args(); row=args.row; out=args.out;out.mkdir(parents=True,exist_ok=True)
    t0=time.monotonic(); tries=0
    ds=pool(row); print('pool',row,len(ds),flush=True)
    # Interleave both orientations; shallow trees first, then exact larger frames.
    for k in (4,6,8,10,12):
        for D in ds:
            for rev in (1,0):
                if time.monotonic()-t0>args.seconds:
                    print('budget',tries,flush=True);return
                tries+=1
                cert=check(M[row],D,rev,k,certificate=True)
                if cert:
                    code=str(rev)+''.join('0123456789abcdefghijklmnopqrstuvwxyz'[x] for x in D)
                    print('HIT',row,M[row],code,k,tries,flush=True)
                    (out/'hit.txt').write_text(f'{row} {M[row]} {code} {k}\n')
                    (out/'Raw30MacroGrammar.lean').write_text('import MacroFARBridge\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace BB6Coverage.Agent32MacroGrammar\n'+emit(row,M[row],code,k)+'\nend BB6Coverage.Agent32MacroGrammar\n')
                    return
            if tries%40==0:print('progress',k,tries,round(time.monotonic()-t0,1),flush=True)
    print('exhausted',tries,flush=True)
if __name__=='__main__':main()
