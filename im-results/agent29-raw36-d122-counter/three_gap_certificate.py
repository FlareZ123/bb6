"""Exact finite-state closure certificate for the three D122 gap-return candidates.
Run python three_gap_certificate.py (no dependencies). The DFA is an
inductive invariant of the PARTIAL gap-word transducer, not yet a standalone
original-machine Lean theorem. The transition compiler follows the recursive
rules in ThreeGapTransducer.md.
"""
DFA = [[1,2,1,1],[1,1,1,1],[3,4,1,1],[1,5,1,1],[1,6,7,8],[6,9,10,11],[1,1,1,1],[1,12,1,13],[1,1,14,1],[1,15,1,1],[1,16,1,1],[1,1,17,1],[1,18,1,1],[1,19,1,1],[1,6,1,1],[6,1,1,1],[1,20,1,1],[1,21,1,1],[1,22,1,1],[1,23,1,1],[1,24,1,1],[1,25,14,1],[1,26,1,1],[1,27,28,1],[1,29,30,1],[1,31,1,1],[32,33,34,1],[1,35,1,1],[1,36,37,1],[38,39,1,1],[1,40,1,1],[1,41,42,1],[1,43,1,1],[1,26,44,1],[1,45,1,46],[1,27,47,48],[1,1,1,48],[1,1,1,49],[1,49,1,1],[1,29,50,1],[1,1,8,1],[1,51,44,1],[1,1,1,52],[53,1,1,1],[1,54,1,1],[1,55,1,1],[1,38,1,1],[1,56,37,1],[1,53,1,1],[1,1,57,1],[1,58,14,1],[32,41,59,1],[1,60,1,1],[1,8,1,1],[1,61,1,1],[1,62,63,1],[1,64,1,48],[1,65,1,1],[1,66,8,1],[1,67,1,52],[1,68,1,1],[1,57,1,1],[1,69,1,1],[1,70,37,1],[1,71,1,1],[1,1,72,1],[1,73,74,1],[1,55,1,1],[1,1,53,1],[1,62,63,46],[1,64,1,46],[1,75,76,1],[1,77,1,1],[1,78,44,1],[1,67,1,79],[38,80,1,1],[1,81,1,1],[1,1,72,1],[82,83,84,1],[1,85,1,1],[1,75,76,61],[1,66,49,1],[1,86,1,1],[1,78,87,1],[1,67,1,46],[1,88,1,1],[38,1,1,1],[1,54,72,1],[1,1,38,1]]
ACCEPT = {6, 45, 77}

def reduce_buf(mode,b,dec,eof=False):
    out=[]
    def emit(p):
        nonlocal dec
        p=list(p)
        if dec and p:
            if p[0]<=0:raise ValueError('dec')
            p[0]-=1;dec=False
        out.extend(p)
    while True:
        if mode=='I':
            emit(b);b=()
            return ('I',(),dec),tuple(out)
        if not b:
            if not eof:return (mode,b,dec),tuple(out)
            emit((1,) if mode=='G' else (2,1));return ('I',(),dec),tuple(out)
        d=b[0];t=b[1:]
        if d==0:raise ValueError('G/H starts zero')
        if d==3:
            if mode=='G':emit((1,1));mode='I';b=t;continue
            if not t and not eof:return (mode,b,dec),tuple(out)
            if t and t[0]==0:emit((2,1));mode='H';b=t[1:];continue
            emit((3,));mode='H';b=t;continue
        if d==2:
            if not t:
                if not eof:return (mode,b,dec),tuple(out)
                emit((1,1) if mode=='G' else (3,2,1));return ('I',(),dec),tuple(out)
            e=t[0];u=t[1:]
            if e==0:raise ValueError('20')
            if mode=='G':emit((1,1,e-1));mode='I';b=u;continue
            if e==1:emit((2,1));mode='H';b=u;continue
            emit((3,));mode='H';b=(e-1,)+u;continue
        if d!=1:raise ValueError('digit')
        if not t:
            if not eof:return (mode,b,dec),tuple(out)
            emit((2,1) if mode=='G' else (1,1,0));return ('I',(),dec),tuple(out)
        e=t[0];u=t[1:]
        if e==0:
            if not u:
                if not eof:return (mode,b,dec),tuple(out)
                emit((1,) if mode=='G' else (2,1));return ('I',(),dec),tuple(out)
            f=u[0];v=u[1:]
            if f in (0,3):raise ValueError('100/103')
            if mode=='G':emit((1,f+1));mode='I';b=v;continue
            emit((2,));mode='G';b=(f,)+v;continue
        if e==1:
            if not u and not eof:return (mode,b,dec),tuple(out)
            if u and u[0]==0:
                emit((2,1) if mode=='G' else (1,1,0));mode='H';b=u[1:];continue
            emit((3,) if mode=='G' else (1,1));mode='H';b=u;continue
        if mode=='G':
            emit((2,));mode='G';b=(e-1,)+u;continue
        emit((1,1));mode='G';b=(e-1,)+u;dec=True

def transducer(startmode,dec=False):
    start=(startmode,(),dec);states=[start];ix={start:0};edges=[];ends=[]
    for s in states:
        row=[]
        for d in range(4):
            try:t,o=reduce_buf(s[0],s[1]+(d,),s[2])
            except ValueError:row.append(None);continue
            if t not in ix:ix[t]=len(states);states.append(t)
            row.append((ix[t],o))
        edges.append(row)
        try:t,o=reduce_buf(*s,eof=True);ends.append(o)
        except ValueError:ends.append(None)
    return states,edges,ends

def rd(s,w):
    for d in w:s=DFA[s][d]
    return s

def check():
    states,edges,ends=transducer('H',True)
    assert len(states)==21
    assert len(DFA)==89
    assert rd(0,(1,0,1,0)) in ACCEPT
    start=(0,0,rd(0,(1,)))
    q=[start];seen={start};accepted=0
    for a,b,c in q:
        if a in ACCEPT:
            end=ends[b] if b>=0 else None
            assert end is not None and rd(c,end) in ACCEPT,(a,b,c,end)
            accepted+=1
        for d in range(4):
            e=edges[b][d] if b>=0 else None
            t=(DFA[a][d],e[0],rd(c,e[1])) if e is not None else (DFA[a][d],-1,0)
            if t not in seen:seen.add(t);q.append(t)
    print('PASS: DFA states',len(DFA),'transducer states',len(states),
          'reachable triples',len(q),'accepting input triples',accepted)
    return q

if __name__=='__main__':check()
