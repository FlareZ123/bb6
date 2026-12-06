"""Symbolic insertion certificate for 64-sweep return of B^(n+2).
Uses the exact run map from check.py. Three local insertion cases are
proved by the normal span identity and the untouched terminal suffix;
finite tests at n=1,2,7 are sanity checks, not the proof of general n.
"""
from check import run_step, alt

def marker_step(s,pos):
    k=0;p=0;out=[]
    def emit(w):
        nonlocal p
        for x in w:
            if x=='1':p+=1
            else:out.append(p);p=0
    marker=None;scanned=False
    while 2*k+1<len(s) and s[2*k+1]==1:
        a=s[2*k]
        if pos==2*k:
            scanned=True
            if p==3:
                # Any inserted B span has unchanged runs and leaves pending 3.
                marker=len(out)
            elif a==4:
                # First inserted B absorbs p, remaining B^n untouched,
                # exactly as the original B absorbed p before insertion.
                emit(alt(a,0)+'111');marker=len(out);k+=1;continue
            else:raise ValueError(('unaligned pending',p,a,s,pos))
        if pos==2*k+1:raise ValueError(('middle scanned pair',s,pos))
        emit(alt(a,0)+'111');k+=1
    tail=s[2*k:];a=tail[0] if tail else 0
    b=tail[1] if len(tail)>1 else 0
    c=tail[2] if len(tail)>2 else 0
    d=tail[3] if len(tail)>3 else 0
    if b>=2:
        emit(alt(a,0)+'1110'+'1'*(b-2)+'0');cons=2
    elif c:
        emit(alt(a,1)+'0101'+'1'*(c-1)+'0');cons=3
    elif d:raise ValueError('bad')
    else:emit(alt(a,1)+'01110');cons=4
    tail_start=min(len(s),2*k+cons)
    if marker is None:
        if pos>=tail_start:
            # Inserted span lies entirely in unchanged suffix.
            marker=len(out)+pos-tail_start
        elif pos==2*k+1 and b==4 and tail[2:3]==(1,):
            # Terminal consumes first run of the first B; the remaining
            # 1 and n extra B pairs stay in suffix. Clock unchanged.
            marker=len(out)+1
        else:raise ValueError(('terminal',s,pos,k,cons))
    assert p==0
    new=tuple(out)+s[tail_start:]
    assert new==run_step(s)
    for n in (1,2,7):
        assert run_step(s[:pos]+(4,1)*n+s[pos:])==new[:marker]+(4,1)*n+new[marker:]
    return new,marker,scanned

def certificate():
    s=(4,1)*2+(3,);pos=2;count=0;clock=0
    for i in range(64):
        k=0
        while 2*k+1<len(s) and s[2*k+1]==1:k+=1
        tail=s[2*k:];a=tail[0] if tail else 0
        b=tail[1] if len(tail)>1 else 0
        c=tail[2] if len(tail)>2 else 0
        t0=8 if b>=2 or c==0 else 6
        g=int(b<2)^(a&1)
        cost=sum(2*x+8+2*(x%2) for x in s[:2*k:2])+2*a+t0+3+2*g
        new,marker,scanned=marker_step(s,pos)
        print(i,pos,marker,int(scanned),cost,','.join(map(str,s)))
        count+=int(scanned);clock+=cost;s,pos=new,marker
    prefix=(3,1,4,1)+(3,1)*9+(4,1,3,1)
    assert pos==len(prefix)==26
    assert s==prefix+(4,1)*4+(3,)
    assert count==10 and clock==5780
    print('64-sweep symbolic return: prefix',prefix,'extra B span at',pos,
          'base suffix',s[pos:],'clock',clock,'+',count*16,'* n')
if __name__=='__main__':certificate()
