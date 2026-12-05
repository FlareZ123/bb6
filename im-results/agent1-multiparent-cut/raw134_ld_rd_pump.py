#!/usr/bin/env python3
"""Check an exact four-phase all-n nonhalting certificate, not a bounded orbit.
Words are nearest-first, L includes the scanned cell, implicit zeros follow.
A term [w,false] is a literal, [w,true] denotes w**n for all n>=0.
The algebra and finite-prefix lemma are justified in Raw134LdRDPump.md.
"""
from pathlib import Path
from collections import defaultdict
import hashlib, json, base64, zlib, argparse

HERE = Path(__file__).resolve().parent
HASH = "501644c7eae512065553076ff069ef4b82f6eb4fc10b1049e12d0b4efb3779bb"
IDS = ("4", "13", "24", "32")
CLOCK = {"4":(3748,3716,1224),"13":(3908,3900,1296),
         "24":(4408,4392,1456),"32":(4078,4054,1340)}
def load():
    raw=zlib.decompress(base64.b64decode((HERE/"raw134_ld_rd_pump.json.zlib.b64").read_text()))
    assert hashlib.sha256(raw).hexdigest()==HASH
    return json.loads(raw)

# Laurent polynomials in x,y, with integer coefficients.
def add(*ps):
    d=defaultdict(int)
    for p in ps:
        for k,v in p.items(): d[k]+=v
    return {k:v for k,v in d.items() if v}
def neg(p): return {k:-v for k,v in p.items()}
def shift(p,x=0,y=0): return {(a+x,b+y):v for (a,b),v in p.items()}
def mul(p,q):
    d=defaultdict(int)
    for (a,b),v in p.items():
        for (c,e),w in q.items(): d[a+c,b+e]+=v*w
    return {k:v for k,v in d.items() if v}
def denom(ds):
    p={(0,0):1}
    for m in sorted(ds): p=add(p,neg(shift(p,x=m)))
    return p
def wpoly(w): return {(i,0):1 for i,c in enumerate(w) if c=="1"}
def lengths(*es): return {len(w) for e in es for w,r in e if r}
def numerator(expr,ds):
    ans={}; a=b=0
    for w,rep in expr:
        assert all(c in "01" for c in w)
        p=wpoly(w)
        if rep:
            assert len(w)>0
            num=mul(p,denom(ds-{len(w)}))
            num=add(num,neg(shift(num,y=len(w))))
            ans=add(ans,shift(num,a,b)); b+=len(w)
        else:
            ans=add(ans,shift(mul(p,denom(ds)),a,b)); a+=len(w)
    return ans
def expand(expr,n): return "".join(w*(n if rep else 1) for w,rep in expr)
def prefix(expr,p):
    # For n>=d, the first nonempty repeat (if encountered) alone fills
    # every remaining position of a d-bit prefix. Hence this finite
    # check proves all n, including the zero-copy boundary.
    d=len(p)
    return all((expand(expr,n)+"0"*d)[:d]==p for n in range(d+1))
def fixed_eq(a,b,p,q):
    ds=lengths(a,b)
    A,B=numerator(a,ds),numerator(b,ds)
    P,Q=numerator([(p,False)],ds),numerator([(q,False)],ds)
    return prefix(a,p) and B==add(Q,shift(add(A,neg(P)),x=len(q)-len(p)))
def consume_eq(a,b,p,w):
    # Prove a=p w**n U, b=p U for one common (parameter-dependent)
    # infinite zero-padded tail U, not just equality at samples.
    assert w
    ds=lengths(a,b)|{len(w)}
    A,B=numerator(a,ds),numerator(b,ds)
    P=numerator([(p,False)],ds)
    PW=numerator([(p,False),(w,True)],ds)
    return prefix(b,p) and A==add(PW,shift(add(B,neg(P)),y=len(w)))
def equal_expr(a,b,plus=0):
    ds=lengths(a,b)
    A,B=numerator(a,ds),numerator(b,ds)
    # y=x**n, so n+1 replaces y by x*y.
    if plus: B={(i+j*plus,j):v for (i,j),v in B.items()}
    return A==B

def machine(t):
    assert len(t)==36
    tab=[t[i:i+3] for i in range(0,36,3)]
    assert tab.count("---")==1 and tab[5]=="---"
    for m in tab:
        assert m=="---" or (m[0] in "01" and m[1] in "LR" and m[2] in "ABCDEF")
    return tab

def check_trace(tab,seq,summary):
    # A finite rectangle of known cells. Never inspect an opaque tail.
    # Head-relative prefix endpoints after execution must be exact.
    q,L,R,q1,L1,R1=summary
    assert L and all(c in "01" for c in L+R+L1+R1)
    assert seq
    tape={-i:int(c) for i,c in enumerate(L)}
    tape.update({i+1:int(c) for i,c in enumerate(R)})
    h=0
    for s in seq:
        assert h in tape
        idx=q*2+tape[h]
        assert idx==ord(s)-65
        m=tab[idx]; assert m!="---"
        tape[h]=int(m[0]); h+=1 if m[1]=="R" else -1; q=ord(m[2])-65
    assert q==q1 and h in tape
    assert L1=="".join(str(tape[i]) for i in range(h,-len(L),-1))
    assert R1=="".join(str(tape[i]) for i in range(h+1,len(R)+1))

def check_seg(tab,a,b,seg):
    rep,seq,summary=seg
    check_trace(tab,seq,summary)
    q,L,R,q1,L1,R1=summary
    q0,A,B=a; z,C,D=b
    assert q0==q and z==q1
    if not rep:
        assert fixed_eq(A,C,L,L1) and fixed_eq(B,D,R,R1)
    elif L.startswith(L1) and R1.startswith(R):
        assert q==q1
        assert consume_eq(A,C,L1,L[len(L1):])
        assert consume_eq(D,B,R,R1[len(R):])
    elif L1.startswith(L) and R.startswith(R1):
        assert q==q1
        assert consume_eq(B,D,R1,R[len(R1):])
        assert consume_eq(C,A,L,L1[len(L):])
    else:
        raise AssertionError("not a prefix-transfer pump")
    return len(seq)

def check_root(tab,ticks,target):
    # Independent absolute-coordinate blank-tape simulation.
    tape=set(); q=h=0
    for _ in range(ticks):
        m=tab[2*q+(h in tape)]; assert m!="---"
        if m[0]=="1": tape.add(h)
        else: tape.discard(h)
        h+=1 if m[1]=="R" else -1; q=ord(m[2])-65
    q0,L,R=target
    assert q==q0
    expected={h-i for i,c in enumerate(expand(L,0)) if c=="1"}
    expected.update({h+i+1 for i,c in enumerate(expand(R,0)) if c=="1"})
    assert expected==tape

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--dump",action="store_true",help="display decompressed finite witness")
    args=parser.parse_args()
    w=load()
    if args.dump:
        print(json.dumps(w,indent=2)); return
    assert w["version"]==1 and tuple(w["rows"])==IDS
    roster=[x.split() for x in (HERE/"raw134_ld_frontier.tsv").read_text().splitlines()[1:] if x.strip()]
    ps=w["phases"]; assert [p["phase"] for p in ps]==[5,6,7,8]
    root=ps[0]["boundary"][0]
    assert root[0]==2 and not root[2]
    # Named starting family, including scanned zero; n=0 at k=1.
    P="011101011011110111100111010110011101011"
    W="11101011111010110011101011"
    V="011011"
    assert equal_expr(root[1],[(P+W,False),(W,True),(V*2,False),(V,True)])
    for j,p in enumerate(ps):
        a=p["boundary"][-1]
        b=ps[(j+1)%4]["boundary"][0]
        assert a[0]==b[0]
        assert equal_expr(a[1],b[1],int(j==3))
        assert equal_expr(a[2],b[2],int(j==3))
    for i in IDS:
        a,d,e,f=roster[int(i)-1]
        t="".join(["1RB",a,"1RC","0LB","0RD","---","1RE",d,"0RF",e,"1LD",f])
        row=w["rows"][i]; assert t==row["table"]
        tab=machine(t)
        check_root(tab,row["root"],root)
        fixed=repeat=count=0
        for p in ps:
            b=p["boundary"]; ss=p["variants"][i]
            assert len(b)==len(ss)+1
            for j,s in enumerate(ss):
                dt=check_seg(tab,b[j],b[j+1],s); count+=1
                if s[0]: repeat+=dt
                else: fixed+=dt
        assert (row["root"],fixed,repeat)==CLOCK[i] and fixed>0
        print("ROW",i,t,"root",row["root"],"cycle",fixed,"+",repeat,"* n;",
              count,"exact local traces, universal identities PASS")
    print("All four blank runs avoid C1 forever by induction on n.")
if __name__=="__main__": main()
