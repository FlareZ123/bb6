"""Exact finite nonhalting certificate for Raw133 F02 E1-hole.

No training samples, simulation cutoffs, or candidate decisions are trusted.
Regenerate the complete bounded macro partition and check the DFA on every
possible prefix and suffix state. Run without python -O (assertions are checks).
"""
from pathlib import Path
import json
from functools import lru_cache

C=json.loads(Path(__file__).with_name("f02_e1_regular_certificate.json").read_text())
LITERAL="1RB0LF1RC0RB0RD1LD1LE1LA0LA---1RF0LC"
assert C["literal"]==LITERAL
A="01ab$"
assert C["alphabet"]==A
T=C["transition"]
accept=set(C["accept"])
N=len(T)
assert N==91 and all(len(row)==5 and all(type(x)==int and 0<=x<N for x in row) for row in T)
assert accept<=set(range(N))
assert T[0][0]==0  # arbitrary far-left blank padding
M=[]
for i in range(0,36,3):
    s=LITERAL[i:i+3]
    M.append(None if s=="---" else (s[0],1 if s[1]=="R" else -1,ord(s[2])-65))

def run(q,w):
    for b in w:q=T[q][A.index(b)]
    return q

# Verify the entire accepted language is well formed, with canonical right
# skeleton (not ending in 01), one A marker, and a single terminal $.
def shape(g,b):
    if g=="L":
        return "L" if b in "01" else "R" if b in "ab" else "dead"
    if g.startswith("R"):
        if b in "01":return "R"+(g[1:]+b)[-2:]
        if b=="$" and g!="R01":return "end"
    return "dead"
todo=[(0,"L")];seen=set(todo)
for q,g in todo:
    assert q not in accept or g=="end", ("malformed",q,g)
    for i,b in enumerate(A):
        z=T[q][i],shape(g,b)
        if z not in seen:seen.add(z);todo.append(z)

# Exact raw zipper interpreter. L,R sentinels in the local identities
# represent arbitrary unvisited tails: querying a sentinel fails.
def ziprun(q,l,r,n):
    for _ in range(n):
        assert not l or l[0] in "01"
        z=M[2*q+int(l[0] if l else "0")]
        assert z is not None
        w,di,q=z
        if di==1:
            assert not r or r[0] in "01"
            l=(r[:1] or "0")+w+l[1:];r=r[1:]
        else:
            l=l[1:];r=w+r
    return q,l,r
def stripQ(p):
    n=0
    while p.endswith("01"):p=p[:-2];n+=1
    return p,n
q,l,r=ziprun(0,"","",C["entry"])
assert q==0
l=l.rstrip("0");r=r.rstrip("0")
p,m=stripQ(r)
word=l[1:][::-1]+("b" if l.startswith("1") else "a")+p+"$"
assert word==C["entry_word"] and m==C["tail"] and m>=1 and run(0,word) in accept

# All-time alternating-tail bounce; the first and fourth identities can
# be repeated any number of times, with the two middle fixed bridges.
assert ziprun(0,"0L","1101R",6)==(0,"001L","11R")
assert ziprun(0,"0L","11",7)==(0,"1001L","01")
assert ziprun(0,"1001L","01",7)==(0,"101L","110")
assert ziprun(0,"101L","11R",6)==(0,"1L","1101R")
# The extra trailing zero in the third output represents the same blank
# continuation, and may be dropped before the final repetitions.

# Regenerate every symbolic A-to-A macro path, branching on each initial
# tape bit first read, never on a cell already overwritten.
# 'bad' includes both the actual undefined row and a failure to return
# by the horizon. Absence of such paths is checked, not assumed.
def macros(horizon):
    out=[]
    def dfs(q,h,orig,now,n):
        if (q==0 and n) or n==horizon:
            if h not in orig:
                for bit in (0,1):
                    dfs(q,h,{**orig,h:bit},{**now,h:bit},n)
                return
            lo,hi=min(orig),max(orig)
            li="".join(str(orig[i]) for i in range(0,lo-1,-1))
            ri="".join(str(orig[i]) for i in range(1,hi+1))
            lf="".join(str(now[i]) for i in range(h,lo-1,-1))
            rf="".join(str(now[i]) for i in range(h+1,hi+1))
            out.append((li,ri,lf,rf,n,q!=0))
            return
        if h not in now:
            for bit in (0,1):
                dfs(q,h,{**orig,h:bit},{**now,h:bit},n)
            return
        z=M[2*q+now[h]]
        if z is None:
            lo,hi=min(orig),max(orig)
            li="".join(str(orig[i]) for i in range(0,lo-1,-1))
            ri="".join(str(orig[i]) for i in range(1,hi+1))
            out.append((li,ri,"","",n,True));return
        w,di,q2=z
        dfs(q2,h+di,orig,{**now,h:int(w)},n+1)
    dfs(0,0,{},{},0)
    return out

# A rule describes the rewrite of the word surrounding the A marker.
# mode 2 preserves a suffix of at least two bits followed by $, mode 0
# includes the terminal $ literally. need is the number of Q pairs
# consumed from the unbounded right tail, delta its net change.
def rewrites(ms):
    out=[]
    for li,ri,lf,rf,n,bad in ms:
        src=li[1:][::-1]+("b" if li[0]=="1" else "a")
        dst=lf[1:][::-1]+("b" if lf.startswith("1") else "a")
        # For a nonempty untouched suffix of >=2 cells, its ending
        # decides canonicality, so normalization is unnecessary.
        out.append((src+ri,dst+rf,2,bad,0,0,n))
        # A0 with p=11 uses the proved bounce instead. Every A0
        # ordinary macro has right prefix length >=2, and the sole
        # length-2 A0 prefix is 01, so the mode-2 rules cannot match it.
        if li[0]=="0":assert len(ri)>=2 and (len(ri)>2 or ri=="01")
        for tail in ("","0","1"):
            p=ri+tail
            if p.endswith("01") or (li[0]=="0" and p=="11"):continue
            pp,c=stripQ(rf+tail)
            out.append((src+p+"$",dst+pp+"$",0,bad,c,0,n))
        # If the read prefix crosses $, all additional bits must
        # match the first bits of (01)^m. The unmatched 1 after an
        # odd-length consumption belongs to the new skeleton.
        for k in range(len(ri)):
            p=ri[:k];extra=ri[k:];need=(len(extra)+1)//2
            if p.endswith("01") or (li[0]=="0" and p=="11"):continue
            if extra!=("01"*need)[:len(extra)]:continue
            pp,c=stripQ(rf+("1" if len(extra)%2 else ""))
            out.append((src+p+"$",dst+pp+"$",0,bad,c-need,need,n))
    out.append(("a11$","b11$",0,False,1,0,0))
    return list(dict.fromkeys(out))

# All possible far-left contexts are exactly the DFA states reachable
# by a word of bits. All possible untouched right suffixes are recognized
# by a finite product walk of the input and output DFA states, with a
# two-bit minimum length followed by a terminal $.
prefix={0};work=[0]
for q in work:
    for b in range(2):
        t=T[q][b]
        if t not in prefix:prefix.add(t);work.append(t)

@lru_cache(None)
def suffix_check(x,y,minimum,bad):
    # y is ignored for a bad path: check absence of any accepting input.
    seen={(x,y,minimum)};work=list(seen);matched=False
    for p,q,k in work:
        if k==0 and T[p][4] in accept:
            matched=True
            assert not bad, ("unsafe accepted suffix",x,y,p,q)
            assert T[q][4] in accept, ("closure failure",x,y,p,q)
        for b in range(2):
            z=T[p][b],T[q][b],max(k-1,0)
            if z not in seen:seen.add(z);work.append(z)
    return matched

ms=macros(C["macro_horizon"]);rs=rewrites(ms)
matched=0;cross=0
for src,dst,mode,bad,delta,need,n in rs:
    for q in prefix:
        x=run(q,src);y=run(q,dst)
        if mode==0:
            ok=x in accept
            if ok:
                assert not bad, ("unsafe exact macro",q,src)
                assert y in accept, ("exact closure failure",q,src,dst)
        else:
            ok=suffix_check(x,y,2,bad)
        if not ok:continue
        matched+=1
        if need:
            cross+=1
            assert need==1 and delta>=-1 and dst.endswith("a11$"), (src,dst,need,delta)
        else:
            assert delta>=0
# At a non-bounce boundary m>=1; at a bounce boundary m>=0 suffices.
# Every tail-consuming macro enters a bounce boundary, and the bounce
# increases m by one. Thus all accepted macros are executable forever.
assert C["macro_horizon"]==16 and len(ms)==69 and len(rs)==276 and cross==3
print(f"PASS: {N} DFA states; {len(prefix)} prefix contexts; {len(ms)} complete symbolic macros; {len(rs)} rewrites; {matched} matched rule/context pairs; {cross} safe tail-consuming pairs")
