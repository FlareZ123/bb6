"""Finite protocol traces and ternary-controller suspension reconstruction."""
from dataclasses import dataclass
from ternary_controller import block

def hx(xs): return ''.join(f'{x:X}' for x in xs)
def word(s): return tuple(int(c,16) for c in s)

@dataclass
class Phase:
    output: tuple
    cost: int
    # Before each child D request: (token tape, cost excluding child D calls).
    calls: list

def phase(s):
    """Abstract D excursion; child A toggles/restores first bit, child D returns F."""
    s=list(s);i=0;q='D';o=0;bit=0;cost=0;calls=[];seen=set()
    while i>=0:
        if i==len(s):
            if q=='A':
                q='B' if bit==0 else 'C';bit^=1;cost+=1
            elif q=='D' and not bit:
                calls.append((tuple(s),cost));q='F'
            else:raise ValueError(('protocol',q,bit,tuple(s)))
            i-=1;o=3
        key=tuple(s),i,q,o,bit
        if key in seen:raise ValueError(('cycle',key))
        if len(seen)>100000:raise ValueError('abstract trace limit')
        seen.add(key)
        b,q,d,t=block(s[i],q,o);s[i]=b;cost+=t;i+=d;o=0 if d==1 else 3
    if q!='F' or s[0]>=8 or bit:raise ValueError(('return',q,s,bit))
    return Phase(tuple(s),cost,calls)

def overhead(kind,k):
    p=14 if k==1 else 69*3**(k-2)-9
    return p if kind=='P' else p-2 if kind=='R' else 2*p-3

def before(kind,k,j):
    """Prefix tape and primitive overhead before zero-based D request j."""
    assert k>=1 and 0<=j<(2 if kind=='Q' else 1)*3**(k-1)
    if k==1:
        if kind=='Q':return (9 if j==0 else 13,),4 if j==0 else 21
        return (13,),10 if kind=='P' else 8
    m=3**(k-2)
    if kind!='Q':
        c=10 if kind=='P' else 8
        if j<2*m:lead,sub=13,'Q'
        else:lead,sub,j,c=12,'R',j-2*m,c+overhead('Q',k-1)+1
    else:
        c=4
        if j<2*m:lead,sub=9,'Q'
        elif j<3*m:lead,sub,j,c=8,'R',j-2*m,c+overhead('Q',k-1)+1
        elif j<5*m:lead,sub,j,c=13,'Q',j-3*m,c+overhead('Q',k-1)+1+overhead('R',k-1)+25
        else:lead,sub,j,c=12,'R',j-5*m,c+2*overhead('Q',k-1)+overhead('R',k-1)+27
    s,t=before(sub,k-1,j);return (lead,)+s,c+t
