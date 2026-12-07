"""Exact affine symbolic sweep certificate for Raw30 OneRE/1LA row39.

Each sweep is a finite-state transducer derived from the source-accepted
Raw30OneREOneLAR39Macro.lean. Every repeated block is checked to be a
parser-state loop; the checks are for all k, not extrapolated simulations.
"""
C={'11':('11',False,2),'001':('111',False,5),'011':('001',False,3),
   '0101':('1111',False,10),'0100':('11#1',True,10),
   '10':('#1',True,2),'000':('1#1',True,5)}
T={'11':('10',False,6),'001':('110',False,11),'0111':('0110',False,4),
   '10':('1#11',True,8),'000':('11#11',True,13),
   '0110':('011#11',True,6),'010':(None,True,3)}

def feed(rules,state,w):
    out=[];cost=0
    prefixes={p[:j] for p in rules for j in range(len(p))}
    for b in w:
        if state=='B':
            if b=='#':state=''
            else:out.append(b)
        elif state=='A':
            assert b!='#';out.append(b)
        else:
            assert b!='#';state+=b
            if state in rules:
                x,end,c=rules[state]
                assert x is not None,('hole',state)
                out.append(x);cost+=c;state='A' if end else ''
            else:assert state in prefixes,state
    return state,''.join(out),cost

def norm(P,U,S):
    assert '1' in U
    return P.lstrip('0'),U,S.rstrip('0')

def sweep(rules,P,U,S):
    # Slide the repeat cut right using (a b)^k a = a (b a)^k.
    while True:
        p,a,ca=feed(rules,'B','0000'+P)
        q,v,cv=feed(rules,p,U)
        if q==p:break
        assert S and S[0]==U[0],('non-loop',p,q)
        P+=S[0];S=S[1:];U=U[1:]+U[0]
    z,b,cb=feed(rules,q,S+'0000')
    assert z=='A',('unfinished',z)
    assert v and '#' not in v
    # q=p: for every k>=0, P U^k S maps to a v^k b.
    # Reverse orientation and remove only exterior implicit zeros.
    return norm(b[::-1],v[::-1],a[::-1]),ca+cb,cv

def verify(base=10):
    P='1#1100100'+'1'*base;U='1'*164;S='00'+'1'*48+'00'+'1'*4
    start=(P,U,S);c0=c1=0;rows=[]
    for i in range(240):
        (P,U,S),a,b=sweep(T if i%2==0 else C,P,U,S)
        c0+=a;c1+=b;rows.append((i,a,b,P,U,S))
    assert U=='1'*164
    assert P+S==start[0]+'1'*164+start[2]
    def context(p,s):
        return p.rstrip('1'),s.lstrip('1'),len(p)-len(p.rstrip('1'))+len(s)-len(s.lstrip('1'))
    a,b,c=context(start[0],start[2])
    assert context(P,S)==(a,b,c+164)
    assert (c0,c1)==(15608,11726)
    return c0,c1,rows

def check_seed():
    literal='1RB0LD1RC1LF0RD1RE1LB0RE1LA1RC---0LA'
    table=[literal[i:i+3] for i in range(0,36,3)]
    L='1100100'+'1'*10+'00'+'1'*48+'00'+'1'*4
    tape=set();q=h=0
    for n in range(100000):
        if q==0 and h in tape:
            expected={h,h+1}|{h-1-i for i,b in enumerate(L) if b=='1'}
            if tape==expected:
                assert n==2382
                return n
        mv=table[2*q+(h in tape)]
        assert mv!='---'
        if mv[0]=='1':tape.add(h)
        else:tape.discard(h)
        h+=1 if mv[1]=='R' else -1
        q=ord(mv[2])-65
    raise AssertionError('seed not reached')

if __name__=='__main__':
    a,b,rows=verify()
    print('epoch primitive cost',a,b,'sweeps',len(rows))
    print('primitive seed',check_seed())
