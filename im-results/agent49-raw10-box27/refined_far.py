"""Targeted global-factor and depth-residue FAR discoveries.

The descriptors are untrusted heuristics. The same two-sided automaton
certificate checker validates every returned certificate against its exact row.
Keeping the successful descriptor per residual avoids repeating broad searches.
"""
from return_monoid import return_monoid

HINTS = {
    # Expanded descendants (not seen by the first-query census).
    (8,0,11,20,13,13,2,21,11,16,19,10): ("g",26),
    (8,1,11,18,13,13,2,23,22,0,4,24): ("af",3,12,False),
    # D2/20 fully instantiated obstruction: 26-bit suffix, 297/2456 states, 14287 joint states.
    (8,0,11,20,13,13,2,21,11,16,19,2): ("g",26),
    # D2/20 partial-cylinder generator obstruction: 106/4010 stack states, 8219 joint states.
    (8,22,11,20,13,13,2,15,4,-1,6,5): ("af",3,13,False),
    # D2/20: learned return grammar monoid + 2-bit suffix, 15/43 stack states, 729 joint states.
    (8,6,11,20,13,13,2,17,15,22,4,0): ("dfa","d2v20",2),
    # Longer phase alignment closes two D0=2/B1=6 carry rows.
    (8,21,11,6,13,13,2,19,3,1,3,0): ("af",2,16,False),
    (8,21,11,6,13,13,2,19,3,11,3,0): ("af",2,16,False),
    # D0=2, B1 children: exact exceptional descriptors beyond the aligned pool.
    (8,18,11,3,13,13,2,9,22,20,4,0): ("f",2,4),
    (8,18,11,3,13,13,2,9,24,20,4,0): ("f",2,4),
    (8,20,11,3,13,13,2,9,22,20,4,0): ("f",2,4),
    (8,20,11,3,13,13,2,9,24,20,4,0): ("f",2,4),
    (8,20,11,3,13,13,2,13,24,20,4,0): ("f",2,4),
    (8,24,11,8,13,13,2,17,7,15,4,0): ("f",5,2),
    (8,14,11,8,13,13,2,19,16,23,17,0): ("f",2,2),
    (8,16,11,8,13,13,2,23,14,1,17,0): ("gm",4,4),
    (8,16,11,8,13,13,2,23,14,11,17,0): ("gm",4,4),
    (8,16,11,8,13,13,2,23,14,21,17,0): ("f",3,4),
    (8,14,11,8,13,13,2,23,4,21,19,0): ("f",2,2),
    (8,24,11,13,13,13,2,19,2,13,4,0): ("gm",2,2),
    (8,22,11,13,13,13,2,19,4,5,20,0): ("gm",3,4),
    (8,22,11,13,13,13,2,19,4,9,20,0): ("r",6,3,6),
    (8,24,11,13,13,13,2,19,4,5,20,0): ("gm",5,3),
    (8,14,11,4,13,13,2,17,1,21,7,0): ("count",1,8,2,0),
    (8,14,11,4,13,13,2,17,11,21,7,0): ("count",1,8,2,0),
    (8,14,11,4,13,13,2,17,11,21,19,0): ("count",1,8,2,0),
    (8,9,11,18,13,13,2,19,1,24,6,0): ("count",2,4,1,0),
    (8,16,11,6,13,13,2,19,3,21,5,0): ("count",2,6,2,0),
    (8,21,11,6,13,13,2,19,3,-1,5,0): ("count",2,6,2,0),
    (8,23,11,6,13,13,2,19,3,17,16,0): ("count",3,5,2,0),
    (8,23,11,6,13,13,2,19,3,17,17,0): ("count",3,5,1,0),
    (8,21,11,6,13,13,2,19,16,3,5,0): ("count",2,6,2,0),
    (8,17,11,6,13,13,2,23,5,-1,3,0): ("count",2,6,2,0),
    (8,1,11,6,13,13,2,23,3,12,19,0): ("rf",3,1,5,True),
    # D16/5 final two: exact wide suffix closures (1541 and 18946 joint states).
    (8,8,11,18,13,13,16,5,22,-1,4,6): ("g",28),
    (8,8,11,18,13,13,16,5,22,-1,4,8): ("g",38),
    # Four additional 10-bit certificates; avoid the broad rescue pool.
    (8,6,11,20,13,13,16,5,22,-1,4,9): ("g",10),
    (8,8,11,20,13,13,16,5,22,-1,4,1): ("g",10),
    (8,8,11,20,13,13,16,5,22,-1,4,9): ("g",10),
    (8,8,11,20,13,13,16,5,22,-1,4,11): ("g",10),
    # Modular factor occurrence counts distinguish stacks with identical
    # factor sets. The original FAR checker validates every closure.
    (8,19,11,20,13,13,16,8,22,1,-1,6): ("count",3,4,0,0),
    (8,19,11,20,13,13,16,8,22,1,-1,8): ("count",2,4,2,0),
    (8,19,11,20,13,13,16,8,24,1,-1,4): ("count",1,4,0,0),
    (8,23,11,20,13,13,16,8,14,1,-1,1): ("count",2,4,2,0),
    # D16/19 complete residual bank (49 exact closure hints).
    (8,17,11,22,13,13,16,19,3,1,2,-1): ("f",4,1),
    (8,4,11,7,13,13,16,19,21,2,-1,2): ("f",3,6),
    (8,4,11,7,13,13,16,19,23,2,-1,4): ("f",3,6),
    (8,4,11,7,13,13,16,19,23,2,-1,6): ("f",3,6),
    (8,4,11,7,13,13,16,19,23,2,-1,11): ("f",3,6),
    (8,20,11,17,13,13,16,19,21,2,-1,7): ("r",8,1,3),
    (8,21,11,18,13,13,16,19,4,6,-1,1): ("f",4,6),
    (8,-1,11,18,13,13,16,19,23,6,1,9): ("f",5,2),
    (8,1,11,22,13,13,16,19,4,6,4,-1): ("f",4,6),
    (8,12,11,22,13,13,16,19,17,6,4,-1): ("f",3,5),
    (8,-1,11,6,13,13,16,19,23,8,1,9): ("r",6,3,6),
    (8,1,11,22,13,13,16,19,4,8,20,-1): ("r",6,1,5),
    (8,1,11,22,13,13,16,19,4,18,4,-1): ("f",4,6),
    (8,1,11,24,13,13,16,19,4,18,17,-1): ("f",4,6),
    (8,21,11,18,13,13,16,19,4,18,-1,1): ("f",4,6),
    (8,21,11,20,13,13,16,19,4,18,-1,1): ("r",5,3,3),
    (8,-1,11,7,13,13,16,19,21,18,4,1): ("f",4,5),
    (8,13,11,22,13,13,16,19,3,20,-1,18): ("r",5,2,6),
    (8,9,11,-1,13,13,16,19,22,20,4,5): ("f",4,1),
    (8,14,11,-1,13,13,16,19,22,20,4,5): ("f",5,1),
    (8,17,11,-1,13,13,16,19,22,20,4,5): ("f",4,3),
    (8,22,11,-1,13,13,16,19,22,20,4,5): ("f",4,3),
    (8,-1,11,6,13,13,16,19,10,21,3,4): ("r",4,2,6),
    (8,-1,11,6,13,13,16,19,22,21,3,4): ("f",3,2),
    (8,-1,11,6,13,13,16,19,24,21,3,4): ("r",4,2,6),
    (8,9,11,7,13,13,16,19,21,22,-1,4): ("f",3,6),
    (8,4,11,7,13,13,16,19,23,22,-1,4): ("f",3,6),
    (8,1,11,18,13,13,16,19,4,22,-1,18): ("f",4,6),
    (8,-1,11,7,13,13,16,19,23,22,3,18): ("r",5,11,4),
    (8,9,11,-1,13,13,16,19,4,22,18,24): ("r",7,2,4),
    (8,4,11,7,13,13,16,19,-1,23,5,2): ("f",3,4),
    (8,5,11,4,13,13,16,19,-1,23,3,15): ("f",3,6),
    (8,8,11,4,13,13,16,19,-1,23,3,15): ("f",3,6),
    (8,-1,11,6,13,13,16,19,7,23,4,21): ("r",4,1,6),
    (8,-1,11,22,13,13,16,19,21,24,3,6): ("r",5,3,6),
    (8,-1,11,22,13,13,16,19,9,24,4,17): ("f",3,3),
    (8,23,11,-1,13,13,16,19,17,24,4,22): ("f",2,3),
    (8,22,11,4,13,13,16,19,6,9,4,-1): ("count",3,6,3,0),
    (8,22,11,4,13,13,16,19,6,9,19,-1): ("count",3,6,3,0),
    (8,-1,11,24,13,13,16,19,22,9,4,17): ("count",2,3,3,0),
    (8,22,11,4,13,13,16,19,2,9,3,-1): ("af",2,6,False),
    (8,24,11,1,13,13,16,19,2,9,4,-1): ("af",2,6,False),
    (8,24,11,4,13,13,16,19,2,9,4,-1): ("af",2,6,False),
    (8,22,11,4,13,13,16,19,6,9,3,-1): ("af",2,6,False),
    (8,24,11,4,13,13,16,19,6,9,4,-1): ("af",2,6,False),
    (8,-1,11,24,13,13,16,19,6,12,15,4): ("af",2,3,False),
    (8,-1,11,24,13,13,16,19,22,12,11,4): ("af",2,3,False),
    (8,-1,11,24,13,13,16,19,22,12,15,4): ("af",2,3,False),
    (8,23,11,6,13,13,16,19,3,2,17,-1): ("rf",3,1,5,True),
    # D16/20 complete residual FAR bank; paired-counter row is a Lean proof.
    (8,6,11,14,13,13,16,20,1,24,-1,4): ("r",2,1,5),
    (8,23,11,-1,13,13,16,20,1,18,9,3): ("f",5,4),
    (8,3,11,9,13,13,16,20,3,22,-1,2): ("f",3,4),
    (8,7,11,22,13,13,16,20,3,6,-1,20): ("f",2,3),
    (8,7,11,22,13,13,16,20,3,8,-1,20): ("f",3,3),
    (8,-1,11,23,13,13,16,20,5,18,3,7): ("f",2,5),
    (8,2,11,-1,13,13,16,20,21,4,9,17): ("g",22),
    (8,18,11,-1,13,13,16,20,21,4,9,17): ("r",6,11,2),
    (8,18,11,-1,13,13,16,20,21,4,10,17): ("r",3,2,6),
    (8,18,11,-1,13,13,16,20,21,4,16,17): ("r",3,2,6),
    (8,10,11,-1,13,13,16,20,21,4,4,23): ("f",2,4),
    (8,10,11,-1,13,13,16,20,21,4,10,23): ("f",2,4),
    (8,-1,11,17,13,13,16,20,23,2,4,21): ("r",3,4,6),
    (8,6,11,7,13,13,16,20,5,22,-1,2): ("count",2,3,1,0),
    # D16/8 late-query descendants and all hard D16/18 rows.
    (8,21,11,20,13,13,16,8,-1,22,5,2): ("f",4,5),
    (8,21,11,20,13,13,16,8,-1,22,9,2): ("f",4,5),
    (8,17,11,-1,13,13,16,18,1,24,21,2): ("f",4,6),
    (8,12,11,22,13,13,16,18,7,17,-1,4): ("f",5,4),
    (8,-1,11,22,13,13,16,18,19,21,2,13): ("r",5,1,6),
    (8,14,11,2,13,13,16,18,22,-1,23,5): ("f",4,2),
    (8,-1,11,20,13,13,16,18,23,6,19,1): ("f",2,4),
    (8,1,11,-1,13,13,16,18,24,16,3,21): ("f",4,2),
    # Final D16/17 F0-hole row: exact closure, 60/97 stack states,
    # 2240 joint states. Four runs, threshold eight, period three.
    (8,22,11,20,13,13,16,17,7,4,-1,18): ("r",4,8,3),
    # D16/8 and D16/17: targeted exact closure certificates.
    (8,19,11,2,13,13,16,8,1,21,-1,7): ("f",3,4),
    (8,-1,11,18,13,13,16,8,19,22,4,9): ("f",3,4),
    (8,23,11,18,13,13,16,8,-1,24,1,9): ("f",3,4),
    (8,22,11,20,13,13,16,8,-1,2,21,6): ("r",2,1,4),
    (8,22,11,20,13,13,16,8,-1,4,9,24): ("f",2,5),
    (8,24,11,20,13,13,16,8,-1,4,14,21): ("r",2,2,5),
    (8,-1,11,20,13,13,16,8,22,24,4,21): ("r",3,1,4),
    (8,-1,11,22,13,13,16,17,13,4,4,14): ("f",3,4),
    (8,18,11,4,13,13,16,17,22,4,9,-1): ("r",3,2,6),
    (8,2,11,4,13,13,16,17,23,4,7,-1): ("g",15),
    (8,18,11,4,13,13,16,17,24,4,9,-1): ("r",3,2,6),
    (8,10,11,24,13,13,16,17,-1,7,2,4): ("f",5,2),
    (8,22,11,24,13,13,16,17,-1,7,7,4): ("r",4,4,6),
    (8,22,11,15,13,13,16,17,13,22,4,-1): ("f",5,1),
    (8,2,11,-1,13,13,16,17,7,24,18,3): ("f",5,2),
    # D16/6 and D16/7: every last one-hole row has a closed automaton.
    (8,23,11,18,13,13,16,6,19,3,-1,5): ("f",3,4),
    (8,23,11,18,13,13,16,6,19,3,-1,9): ("r",4,1,6),
    (8,22,11,18,13,13,16,7,4,17,-1,12): ("r",6,2,6),
    (8,22,11,20,13,13,16,7,4,6,-1,2): ("r",8,1,4),
    (8,2,11,20,13,13,16,7,24,6,-1,2): ("r",8,1,4),
    (8,2,11,20,13,13,16,7,24,8,-1,2): ("r",5,2,2),
    (8,24,11,20,13,13,16,7,-1,22,7,4): ("r",6,2,2),
    # D16 siblings: exact two-stack closure discoveries.
    (8,7,11,17,13,13,16,3,21,2,9,-1): ("f",5,4),
    (8,-1,11,20,13,13,16,4,23,2,18,21): ("f",3,5),
    (8,-1,11,20,13,13,16,4,23,4,18,21): ("r",5,2,6),
    (8,6,11,18,13,13,16,5,22,-1,4,2): ("r",7,1,4),
    (8,8,11,18,13,13,16,5,22,-1,4,2): ("r",7,1,4),
    (8,6,11,20,13,13,16,5,22,-1,4,2): ("r",7,3,4),
    (8,6,11,20,13,13,16,5,22,-1,4,3): ("f",5,2),
    (8,6,11,20,13,13,16,5,22,-1,4,6): ("f",5,2),
    (8,6,11,20,13,13,16,5,22,-1,4,8): ("f",5,2),
    (8,8,11,20,13,13,16,5,22,-1,4,2): ("r",7,3,4),
    (8,8,11,20,13,13,16,5,22,-1,4,3): ("f",5,2),
    (8,8,11,20,13,13,16,5,22,-1,4,6): ("f",5,2),
    (8,8,11,20,13,13,16,5,22,-1,4,8): ("f",5,2),
    (8,8,11,20,13,13,16,5,22,-1,4,22): ("g",18),
    # D16/D1=1: exact independently discovered closure dimensions
    # (53,81,689), (5,12,68), (13,12,227), (8,12,50), (8,10,42).
    (8,18,11,7,13,13,16,1,4,24,-1,4): ("r",7,3,6),
    (8,18,11,21,13,13,16,1,4,-1,7,7): ("gm",3,2),
    (8,18,11,21,13,13,16,1,4,-1,24,7): ("gm",3,2),
    (8,20,11,7,13,13,16,1,4,22,-1,10): ("gm",3,5),
    (8,20,11,7,13,13,16,1,4,24,-1,10): ("gm",2,5),
    (8,1,11,17,13,13,14,3,4,22,20,-1): ("f",3,4),
    (8,24,11,-1,13,13,14,19,4,11,12,20): ("gm",3,3),
    (8,23,11,-1,13,13,14,19,22,17,4,24): ("r",7,2,3),
    (8,20,11,8,13,13,14,19,4,21,-1,5): ("gm",3,4),
    (8,-1,11,24,13,13,14,19,6,17,20,2): ("gm",4,3),
    (8,20,11,6,13,13,14,19,4,21,-1,5): ("gm",3,4),
    (8,7,11,18,13,13,14,19,24,1,-1,4): ("f",5,4),
    (8,24,11,5,13,13,14,19,4,6,20,-1): ("gm",3,3),
    (8,-1,11,24,13,13,14,19,22,9,4,17): ("f",3,3),
    (8,24,11,-1,13,13,14,19,22,17,4,24): ("r",7,2,3),
    (8,-1,11,16,13,13,14,20,21,17,3,23): ("r",2,1,5),
}

def grams_mod(k,m):
    mask=(1<<k)-1
    def push(x,b):
        a,l=x
        return (((a<<1)|b)&mask,(l+1)%m if a or l or b else 0)
    return (0,0),push

def factors(k,m):
    mask=(1<<k)-1
    def push(x,b):
        a,S,l=x
        n=((a<<1)|b)&mask
        return n,S|(1<<n),(l+1)%m if a or S!=1 or l or b else 0
    return (0,1,0),push

def factor_count(k,m,cap,skip0):
    """Count each k-bit factor up to a cap, then modulo m."""
    mask=(1<<k)-1
    width=(cap+m-1).bit_length()
    field=(1<<width)-1
    def push(x,b):
        a,c=x
        a=((a<<1)|b)&mask
        if skip0 and a==0:return a,c
        pos=a*width
        j=(c>>pos)&field
        if j==0 and a==0 and c==0 and not b:return (0,0)
        n=j+1 if j<cap+m-1 else cap
        return a,(c&~(field<<pos))|(n<<pos)
    return (0,0),push

def aligned_factors(k,m,skipzero=False):
    """Suffix factors indexed by depth residue, not just a global factor set.

    This preserves phase-aligned digit constraints even when the head has
    moved arbitrarily far through the stack. Initial infinite zero padding
    is stationary until the first nonzero cell, like grams_mod.
    """
    mask=(1<<k)-1
    def push(x,b):
        a,l,S=x
        if not a and not l and not S and not b:return x
        n=((a<<1)|b)&mask
        L=(l+1)%m
        return n,L,S|(0 if skipzero and n==0 else 1<<(L*(1<<k)+n))
    return (0,0,0),push

def run_factors(k,cap,mod,with_bit=True):
    """Global factors of completed runs with capped modular run lengths.

    Keep the unfinished top run separately. Appending a different symbol
    finalizes its run and records the last k completed-run symbols.
    """
    def push(x,b):
        bit,n,suf,fs=x
        if bit==b:
            if n==0:return x
            return bit,n+1 if n<cap+mod-1 else cap,suf,fs
        if n==0:return b,1,suf,fs
        sym=(bit,n) if with_bit else n
        f=suf+(sym,)
        return b,1,f[-(k-1):] if k>1 else (),fs|{f}
    return (0,0,(),frozenset()),push

def descriptor(kind,args,rle):
    return {"gm":grams_mod,"f":factors,"r":rle,"count":factor_count,"af":aligned_factors,"rf":run_factors,"dfa":return_monoid,"g":lambda k:(0,lambda x,b:((x<<1)|b)&((1<<k)-1))}[kind](*args)

def hinted(row,learn,rle):
    hint=HINTS.get(tuple(row))
    if hint is None:return None,None
    kind,*args=hint
    desc=descriptor(kind,args,rle)
    c=learn(row,desc,120000)
    if c is None:raise RuntimeError(("saved descriptor no longer closes",row,hint))
    return ("far","hint:"+str(hint)),c


def d16_modular(row,learn):
    if row[6]!=16:return None,None
    for k in range(1,7):
        for m in range(2,7):
            c=learn(row,grams_mod(k,m),30000)
            if c is not None:return ("far",f"d16-gm{k},{m}"),c
    return None,None


def d2_aligned(row,learn):
    """Fast targeted phase-factor pool for the D0=2 branch.

    A complete first-query census found hundreds of exact closures in this
    pool. Use a small joint-state cap; saved exceptional hints are tried first.
    """
    if row[6]!=2:return None,None
    for k in range(1,6):
        for m in range(2,8):
            for skipzero in (False,True):
                c=learn(row,aligned_factors(k,m,skipzero),10000)
                if c is not None:return ("far",f"d2-af{k},{m},{skipzero}"),c
    return None,None

def expanded_literal(row,learn,rle):
    """Expensive rescue only for new complete descendants of an unresolved
    partial cylinder. Do not silently drop any branch if it fails."""
    if -1 in row or row[6] not in (2,3,4):return None,None
    pools=[
      ("g",lambda k:(0,lambda x,b:((x<<1)|b)&((1<<k)-1)),[(k,) for k in range(12,65,2)]),
      ("gm",grams_mod,[(k,m) for k in range(1,7) for m in range(2,9)]),
      ("f",factors,[(k,m) for k in range(1,7) for m in range(1,9)]),
      ("af",aligned_factors,[(k,m,s) for k in range(1,6) for m in range(8,17) for s in (False,True)]),
      ("r",rle,[(k,c,m) for k in range(2,9) for c in range(1,9) for m in range(2,7)]),
      ("count",factor_count,[(k,m,c,s) for k in range(1,4) for m in range(2,9) for c in range(1,4) for s in (0,1)]),
      ("rf",run_factors,[(k,c,m,True) for k in range(1,5) for c in range(1,4) for m in range(2,7)])]
    for name,fun,params in pools:
        for par in params:
            cert=learn(row,fun(*par),120000)
            if cert is not None:
                hint=(name,*par)
                print("expanded literal solved",tuple(row),hint,flush=True)
                return ("far","expanded:"+str(hint)),cert
    return None,None
