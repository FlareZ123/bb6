"""Untrusted exact support-pruning and row-signature stack quotient.
Usage: python minimize_stack_certificate.py input.json output.json
The resulting candidate must still pass the original Lean checker.
"""
import json
import sys

def check(c):
    t = [None if x == "---" else (int(x[0]), x[1] == "R", ord(x[2])-65)
         for x in (c["table"][i:i+3] for i in range(0,36,3))]
    L,R = c["left"],c["right"]
    rows = {tuple(x) for x in c["rows"]}
    assert (0,0,0,0) in rows and [0,0] in L["pop"][0] and [0,0] in R["pop"][0]
    for q,a,l,r in rows:
        assert t[2*q+a] is not None
        w,d,n = t[2*q+a]
        if d:
            j = L["push"][l][w]
            assert [w,l] in L["pop"][j]
            assert all((n,b,j,k) in rows for b,k in R["pop"][r])
        else:
            j = R["push"][r][w]
            assert [w,r] in R["pop"][j]
            assert all((n,b,k,j) in rows for b,k in L["pop"][l])
    return True

def quotient(c,lp,rp):
    out = {**c}
    out["rows"] = [list(x) for x in sorted({(q,a,lp[l],rp[r]) for q,a,l,r in c["rows"]})]
    t = [c["table"][i:i+3] for i in range(0,36,3)]
    for side,p in [("left",lp),("right",rp)]:
        old = c[side]
        n = max(p)+1
        pop = [set() for _ in range(n)]
        push = [[0,0] for _ in range(n)]
        assigned = set()
        for i,g in enumerate(p):
            if g<0: continue
            for b,j in old["pop"][i]:
                if p[j]>=0: pop[g].add((b,p[j]))
            if g not in assigned:
                push[g] = [max(0,p[x]) for x in old["push"][i]]
                assigned.add(g)
        req = {}
        for q,a,l,r in c["rows"]:
            x = t[2*q+a]
            d,w = x[1]=="R",int(x[0])
            i = l if side=="left" else r
            if d!=(side=="left"): continue
            g,dest = p[i],p[old["push"][i][w]]
            if dest<0 or ((g,w) in req and req[g,w]!=dest):
                raise ValueError("required push not congruent")
            req[g,w] = dest
            push[g][w] = dest
        out[side] = {"push":push,"pop":[[list(t) for t in sorted(xs)] for xs in pop]}
    check(out)
    return out

def prune(c):
    maps = []
    for j,side in [(2,"left"),(3,"right")]:
        used = sorted({x[j] for x in c["rows"]}|{0})
        ids = {x:i for i,x in enumerate(used)}
        maps.append([ids.get(i,-1) for i in range(len(c[side]["push"]))])
    return quotient(c,*maps)

def refine(c,side):
    k = 2 if side=="left" else 3
    o = 5-k
    stack = c[side]
    n = len(stack["push"])
    t = [c["table"][i:i+3] for i in range(0,36,3)]
    sig,req = [set() for _ in range(n)],[set() for _ in range(n)]
    for x in c["rows"]:
        q,a = x[:2]
        sig[x[k]].add((q,a,x[o]))
        v = t[2*q+a]
        if (v[1]=="R")==(side=="left"): req[x[k]].add(int(v[0]))
    def partition(sigs):
        ids = {}
        return [ids.setdefault(x,len(ids)) for x in sigs]
    base = [(frozenset(x),frozenset(req[i])) for i,x in enumerate(sig)]
    p = partition(base)
    while True:
        new = partition([(base[i],tuple(p[stack["push"][i][b]] if b in req[i] else -1
                                        for b in [0,1])) for i in range(n)])
        if new==p: return p
        p = new

def minimize(c):
    c = {**c,"table":c["table"].replace("_","")}
    check(c)
    c = prune(c)
    while True:
        sizes = (len(c["left"]["push"]),len(c["right"]["push"]))
        for side in ["left","right"]:
            p = refine(c,side)
            other = "right" if side=="left" else "left"
            op = list(range(len(c[other]["push"])))
            c = quotient(c,p,op) if side=="left" else quotient(c,op,p)
        if sizes==(len(c["left"]["push"]),len(c["right"]["push"])): return c

if __name__=="__main__":
    c = json.load(open(sys.argv[1]))
    d = minimize(c)
    with open(sys.argv[2],"w") as f: json.dump(d,f,separators=(",",":"))
    print("before",len(c["left"]["push"]),len(c["right"]["push"]),len(c["rows"]),
          "after",len(d["left"]["push"]),len(d["right"]["push"]),len(d["rows"]))
