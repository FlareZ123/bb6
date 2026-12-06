#!/usr/bin/env python3
"""D116: unbounded left stack, regular whole-right abstraction.
Usage: python rightdfa_pds.py CAP LEVEL PREFIX_DEPTH SECONDS
A seed outside the saturated backward language would be a certificate
candidate. An abstract bad seed is NOT a concrete halt.
"""
import itertools,collections,time,sys,json
A,E,H,Z=0,1,-1,-2
def rules(K):
    cap=lambda x:min(x,K)
    def dec(b,d):return [b-d] if b<K else list(range(K-d,K+1))
    R=[]
    def add(m,L,G,n,X,Y):R.append((m,tuple(L),tuple(G),n,tuple(X),tuple(Y)))
    for g in [*range(1,K+1),Z]:
        add(A,[],[3,g],A,[3],[g]);add(A,[],[1,1,g],A,[3],[g]);add(A,[],[1,3,g],A,[1,3],[g])
    for x in [*range(1,K+1),H]:
        B=[1,1,H] if x==H else [1,cap(x+1)]
        add(A,[x],[1,2],A,B,[1]);add(A,[x],[1,Z],A,B,[Z]);add(E,[2,x],[],A,B,[])
        for b in range(4,K+1):
            for c in dec(b,1):add(A,[x],[1,b],A,B,[c])
    add(A,[],[2],E,[],[1,0])
    for b in range(4,K+1):
        for c in dec(b,2):add(A,[],[b],E,[],[1,c])
    add(A,[],[Z],E,[],[1,Z])
    for b in range(K+1):add(A,[],[1,0,b],E,[],[cap(b+3)])
    add(A,[],[1,0,Z],E,[],[Z])
    for x in [1,*range(3,K+1)]:add(E,[x],[],E,[],[x])
    add(E,[H],[],A,[1,H],[])
    return R
def grammar(K,level):
    F=set()
    if level>=1:
        F.update((a,c)for a in range(K+1)if a!=1 for c in (0,2))
        F.add((1,1,0))
    if level>=2:
        for a in [0,2,*range(4,K+1)]:
            for c in (0,2):
                for d in range(3 if a==0 else 2):
                    for v in itertools.product(range(K+1),repeat=d):F.add((a,*v,1,c))
    out=set()
    for w in sorted(F,key=lambda w:(len(w),w)):
        if not any(w[i:j] in out for i in range(len(w))for j in range(i+1,len(w)+1)):out.add(w)
    return out
def dfa(K,level,depth=0):
    F=grammar(K,level)
    head={(0,),(2,),(3,0),(1,1,0),(1,3,0)}
    if depth:head.update(itertools.product(range(K+1),repeat=depth))
    patterns={p[::-1]for p in F|head}
    prefixes={p[:j]for p in patterns for j in range(len(p)+1)}
    reject={p[::-1]for p in F}
    states=sorted(prefixes,key=lambda p:(len(p),p)); ids={p:i for i,p in enumerate(states)}
    bad=len(states);states.append(None)
    trans=[]
    for p in states:
        row=[]
        for a in range(K+1):
            if p is None:row.append(bad);continue
            u=p+(a,)
            if any(u[-j:]in reject for j in range(1,len(u)+1)):row.append(bad);continue
            j=len(u)
            while j and u[-j:]not in ids:j-=1
            row.append(ids[u[-j:]if j else ()])
        trans.append(row)
    marks=[]
    for p in states:
        if p is None:marks.append((True,True,True));continue
        begins=lambda w:len(p)>=len(w) and p[-len(w):]==w[::-1]
        marks.append((any(begins(w)for w in [(0,),(3,0),(1,1,0),(1,3,0)]),begins((0,))or begins((2,)),False))
    reach={0};q=collections.deque([0])
    while q:
        i=q.popleft()
        for j in trans[i]:
            if j not in reach:reach.add(j);q.append(j)
    cls={i:0 for i in reach}
    while True:
        sig={};new={}
        for i in sorted(reach):
            s=(marks[i],None if not depth or states[i]is None else states[i][-depth:],tuple(cls[j]for j in trans[i]))
            new[i]=sig.setdefault(s,len(sig))
        if new==cls:break
        cls=new
    reps={c:i for i,c in cls.items()}
    T=[[cls[j]for j in trans[reps[c]]]for c in range(len(reps))]
    M=[marks[reps[c]]for c in range(len(reps))]
    print('right forbidden',len(F),'DFA',len(states),'reachable',len(reach),'minimized',len(T),flush=True)
    return T,M,cls[0],F
def build(K,level,depth):
    T,M,empty,F=dfa(K,level,depth)
    D=len(T); C=2*D;nr=set();aux={};n=C;origin=collections.defaultdict(list);ctx=None
    def run(i,w):
        for a in reversed(w):
            if a==Z:continue
            i=T[i][a]
        return i
    def add(p,x,q,y):
        nonlocal n
        for a in x[:-1]:
            k=(p,a)
            if k not in aux:aux[k]=n;n+=1;nr.add((p,a,aux[k],()))
            p=aux[k]
        rule=(p,x[-1],q,tuple(y));nr.add(rule);origin[rule].append(ctx)
    for m,L,G,nm,X,Y in rules(K):
        for i in ([empty]if Z in G else range(D)):
            p=m*D+run(i,G);q=nm*D+run(i,Y)
            if M[p%D][2]:continue
            ctx=(m,L,G,nm,X,Y,i)
            if L:add(p,L,q,X)
            else:
                for a in [H,*range(1,K+1)]:add(p,[a],q,[*X,a])
    bad=[i for i in range(C)if M[i%D][2]or M[i%D][i//D]]
    return nr,n,D,C,empty,bad,T,M,F,origin
def sat(K,level,depth=0,seconds=120):
    t=time.monotonic();nr,n,D,C,empty,bad,T,M,F,origin=build(K,level,depth)
    print('K level depth',K,level,depth,'controls',C,'states',n,'rules',len(nr),'bad controls',len(bad),flush=True)
    E=collections.defaultdict(int);f=n;n+=1;abc=[H,*range(1,K+1)];why={}
    for p in [f,*bad]:
        for a in abc:E[p,a]|=1<<f;why[p,a,f]=None
    def reach(q,w):
        curr=1<<q
        for a in w:
            nxt=0
            while curr:
                b=curr&-curr;curr^=b;nxt|=E[b.bit_length()-1,a]
            curr=nxt
            if not curr:break
        return curr
    def path(src,word,dst):
        if not word:return [] if src==dst else None
        bits=E[src,word[0]]
        while bits:
            b=bits&-bits;bits^=b;j=b.bit_length()-1
            rest=path(j,word[1:],dst)
            if rest is not None:return [(src,word[0],j)]+rest
        return None
    nr=sorted(nr);it=0
    while time.monotonic()-t<seconds:
        count=0
        for p,a,q,w in nr:
            new=reach(q,w)&~E[p,a]
            if new:
                bits=new
                while bits:
                    b=bits&-bits;bits^=b;j=b.bit_length()-1
                    pp=path(q,w,j);assert pp is not None
                    why[p,a,j]=((p,a,q,w),pp)
                E[p,a]|=new;count+=new.bit_count()
        it+=1
        if it%10==0 or not count:print('iter',it,'new',count,'t',round(time.monotonic()-t,2),flush=True)
        if E[empty,H]&(1<<f):
            print('SEED ABSTRACT BAD',it,'edges',sum(x.bit_count()for x in E.values()),flush=True)
            accepting=[(empty,H,f)];stack=[H];ctrl=empty;concrete=[((),(H,))];turns=0
            def summarize(G):
                i=empty
                for a in reversed(G):i=T[i][a]
                return i
            while accepting:
                edge=accepting[0];j=why[edge]
                if j is None:
                    print('REACH BAD',ctrl,stack,'rightmark',M[ctrl%D] if ctrl<C else None,flush=True);break
                rule,pp=j;accepting=pp+accepting[1:]
                p,a,q,w=rule
                assert ctrl==p and stack[0]==a
                stack=list(w)+stack[1:];ctrl=q
                if rule not in origin:continue
                turns+=1;poss=[]
                for G0,L0 in concrete:
                    for m,L,G,nm,X,Y,i in origin[rule]:
                        u=G[:-1] if Z in G else G;v=Y[:-1] if Z in Y else Y
                        if L0[:len(L)]!=L or G0[:len(u)]!=u:continue
                        tail=G0[len(u):]
                        if Z in G and tail:continue
                        if summarize(tail)!=i:continue
                        nxt=(v+tail,X+L0[len(L):])
                        if nxt not in poss:poss.append(nxt)
                if not poss:
                    print('FIRST SPURIOUS',turns,'origins',origin[rule][:12],'concrete',concrete[:4],flush=True);break
                concrete=poss
                if turns<30:print('step',turns,'ctrl',ctrl,'left',stack[:12],'right',concrete[0][0][:15],flush=True)
            return
        if not count:
            print('CLOSED SAFE',it,'edges',sum(x.bit_count()for x in E.values()),flush=True)
            out={'K':K,'level':level,'depth':depth,'rightDFA':T,'rightMarks':M,'empty':empty,'rightForbidden':sorted(F),'rules':nr,'badControls':bad,'final':f,'edges':[(p,a,[i for i in range(n)if b>>i&1])for (p,a),b in E.items()if b]}
            json.dump(out,open(f'rightdfa-K{K}L{level}D{depth}.json','w'));return
    print('LIMIT',it,'t',round(time.monotonic()-t,2),flush=True)
if __name__=='__main__':sat(*map(int,sys.argv[1:]))
