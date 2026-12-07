"""Targeted global-factor and depth-residue FAR discoveries.

The descriptors are untrusted heuristics. The same two-sided automaton
certificate checker validates every returned certificate against its exact row.
Keeping the successful descriptor per residual avoids repeating broad searches.
"""
HINTS = {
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

def hinted(row,learn,rle):
    hint=HINTS.get(tuple(row))
    if hint is None:return None,None
    kind,*args=hint
    desc={"gm":grams_mod,"f":factors,"r":rle,"count":factor_count,"g":lambda k:(0,lambda x,b:((x<<1)|b)&((1<<k)-1))}[kind](*args)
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
