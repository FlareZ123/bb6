"""Exact finite-factor obstruction for F368 A/right-blank return states.
Run from any directory: python path/to/local_certificate.py
Uses the existing source-linked suffix reduction and separately replays
all primitive steps directly against the literal original table.
Fatality is the unbounded implication MarkerWitness.valuation4666_halts;
this executable also checks the polynomial witness and every local window.
"""
from hashlib import sha256
from pathlib import Path
import json
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "agent45-raw0-far"))
from f368_dyadic import AA, U, V, scanP, suffix_rule, xpow, divmod_dyadic

K = 21
L = 6*K-5
BOUND = 935
VAL = 4666
PERIOD = 8192
TABLE = '1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD'

def bits(P):
    assert P>0
    return bin(P)[3:]

def physical(P,s):
    return ''.join(V if b=='1' else U for b in bits(P))+s

def advance(P,s):
    p,Q=scanP(P)
    rule,raw=suffix_rule(s,p)
    assert rule is not None,raw
    m,v,t=rule
    # Independent block transducer, including primitive-time accounting.
    phase=0; out=[]; ticks=0
    for b in bits(P):
        q=int(b)
        if not phase:
            if q==0: out.append('1');ticks+=8
        elif q==0: out.append('0');ticks+=36
        else: out.extend('01');ticks+=44
        phase ^= q
    assert phase==p and int('1'+''.join(out),2)==Q
    assert raw[0]=='ok'
    return (Q<<m)^v,t,4+ticks+raw[1]+6*len(out)

class Primitive:
    def __init__(self):
        self.moves=[]
        for pair in TABLE.split('_'):
            for i in (0,3):
                w,d,q=pair[i:i+3]
                self.moves.append(None if w=='-' else (int(w),1 if d=='R' else -1,ord(q)-65))
        self.tape=bytearray(2_000_001);self.h=1_000_000
        self.lo=self.h;self.hi=self.h;self.q=0;self.ticks=0
    def run(self,n):
        tape,h,q,lo,hi=self.tape,self.h,self.q,self.lo,self.hi
        moves=self.moves
        for i in range(n):
            action=moves[2*q+tape[h]]
            assert action is not None,('primitive halt',self.ticks+i,h,q)
            tape[h],d,q=action;h+=d
            lo=min(lo,h);hi=max(hi,h)
            assert 0<=h<len(tape)
        self.h,self.q,self.lo,self.hi=h,q,lo,hi;self.ticks+=n
    def check(self,P,s):
        assert self.q==0 and not any(self.tape[self.h:self.hi+1])
        expected=physical(P,s).rstrip('0')
        actual=''.join(map(str,self.tape[self.lo:self.h][::-1])).rstrip('0')
        assert actual==expected,(self.ticks,actual[:100],expected[:100])

def witnesses():
    P,s=1,'';tm=Primitive();found={};states={};head=tail=None
    for n in range(BOUND+1):
        tm.check(P,s)
        w=bits(P)
        if s==AA and scanP(P)[0]==1:
            if head is None and w.startswith('0'*K):
                head=n;states[n]=(P,s,tm.ticks)
            if n==62:
                assert w[1:23]=='0'*22
                tail=(n,w[23:]);states[n]=(P,s,tm.ticks)
            for i in range(K):
                pattern='0'*i+'1'+'0'*(K-1-i)
                j=w.find(pattern)
                if i not in found and j>=0:
                    found[i]=(n,j);states[n]=(P,s,tm.ticks)
        if n==BOUND: break
        P,s,t=advance(P,s);tm.run(t)
    assert head is not None and tail is not None and len(found)==K
    return found,head,tail,states,tm.ticks

def sparse(t):
    target=xpow(1,VAL);T=int(t,2);R=target^T
    residue=[i for i in range(R.bit_length()) if R>>i&1]
    exps=[]
    for r in residue:
        e=r
        while e<len(t)+K-1 or any(abs(e-f)<K for f in exps): e+=PERIOD
        exps.append(e)
    exps.sort()
    assert all(b-a>=K for a,b in zip(exps,exps[1:]))
    P=T^sum(1<<e for e in exps)
    Q,remainder=divmod_dyadic(P^target,PERIOD)
    assert remainder==0
    H=1^xpow(Q,PERIOD-VAL)
    assert H.bit_count()%2==1 and xpow(H,VAL)==P
    assert bits(P).startswith('0'*(K-1))
    assert bits(P).endswith('0'*(K-1)+t)
    return P,H,exps

def factors(text,k):
    return {text[i:i+k] for i in range(len(text)-k+1)}

def windows(P,s):
    # Nearest-first orientation; H marks the A head scanning a blank cell.
    left=physical(P,s)+'0'*L
    return factors(left,L), factors('0'*L+'H'+left[:L],L)

def main():
    found,head,(tail,t),states,ticks=witnesses()
    P,H,exps=sparse(t)
    allowed=[set(),set()]
    for a,b,_ in states.values():
        for dest,fs in zip(allowed,windows(a,b)): dest.update(fs)
    for i,(fs,ok) in enumerate(zip(windows(P,AA),allowed)):
        assert fs<=ok,(i,len(fs-ok))
        print('physical window class',i,'prepared',len(fs),'observed',len(ok))
    record={'K':K,'physical_length':L,'bound':BOUND,'primitive_ticks':ticks,
      'head_round':head,'tail_round':tail,'tail_bits':t,
      'patterns':{str(i):{'round':n,'offset':j} for i,(n,j) in sorted(found.items())},
      'states':{str(n):{'P':hex(a),'suffix':b,'ticks':c} for n,(a,b,c) in sorted(states.items())},
      'valuation':VAL,'period':PERIOD,'exponents':exps,'degree':P.bit_length()-1,
      'prefix_sha256':sha256(bits(P).encode()).hexdigest(),'quotient_parity':H.bit_count()%2}
    print(json.dumps(record,indent=2))
if __name__=='__main__':main()
