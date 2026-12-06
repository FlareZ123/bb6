"""Independent bit reference and run-length map for H074 / F224."""
import itertools
import re
import subprocess
import sys

def word_step(s):
    p=[]; i=0
    while i<len(s):
        if s[i]=='1': p.append('1');i+=1
        elif s[i:i+3]=='010':p.append('b');i+=3
        else:break
    r=s[i:]; mode=0
    if r.startswith('011'):out='1110'+r[3:]
    elif r.startswith('001'):out='0101'+r[3:];mode=1
    elif r.startswith('0001'):return None
    elif r.startswith('0000'):out='01110'+r[4:];mode=1
    elif r in ('','0','00','000'):out='01110';mode=1
    elif r=='01':out='11101110'
    else:raise ValueError(r)
    res=[]
    for t in reversed(p):
        if t=='b':res.append('111');mode=0
        else:res.append(str(mode));mode=1-mode
    return ''.join(reversed(res))+out

def encode(xs): return ''.join('1'*a+'0' for a in xs)
def decode(s):
    assert s.endswith('0')
    return tuple(map(len,s[:-1].split('0')))

def alt(a,g): return ''.join(str(g^((a-i-1)&1)) for i in range(a))

def run_step(xs):
    k=0
    out=[]
    while 2*k+1<len(xs) and xs[2*k+1]==1:
        out.append(alt(xs[2*k],0)+'111')
        k+=1
    tail=xs[2*k:]
    a=tail[0] if tail else 0
    b=tail[1] if len(tail)>1 else 0
    c=tail[2] if len(tail)>2 else 0
    d=tail[3] if len(tail)>3 else 0
    if b>=2:
        out.append(alt(a,0)+'1110'+'1'*(b-2)+'0'+encode(tail[2:]))
    elif c:
        out.append(alt(a,1)+'0101'+'1'*(c-1)+'0'+encode(tail[3:]))
    elif d:
        return None
    else:
        out.append(alt(a,1)+'01110'+encode(tail[4:]))
    return decode(''.join(out))

def finite_map_check():
    count=0
    for n in range(1,7):
        for xs in itertools.product(range(5),repeat=n):
            s=word_step(encode(xs)); y=run_step(xs)
            assert s == (None if y is None else encode(y)),(xs,s,y)
            count+=1
    print('finite map equality:',count,'inputs')

def primitive_check(exe, limit=1500):
    # state, scanned symbol -> (write, shift, next state), D1 unassigned
    table = ('1RB','1RA','1RC','0RE','0RD','1LE',
             '0LE','---','1LF','0LC','0RA','1LC')
    q=0; h=0; ones=set(); t=0; prior_h=0
    def advance(stop):
        nonlocal q,h,t
        while t<stop:
            rule=table[2*q+(h in ones)]
            assert rule!='---',(t,q,h)
            if rule[0]=='1':ones.add(h)
            else:ones.discard(h)
            h+=1 if rule[1]=='R' else -1
            q=ord(rule[2])-ord('A')
            t+=1
    lines=subprocess.check_output([exe,str(limit),'1','verbose'],text=True).splitlines()
    for i,line in enumerate(lines[:-1]):
        m=re.fullmatch(r'(\d+) runs=(\d+) bits=(\d+) clock=(\d+) maxex=(\d+) seq=(.*),',line)
        assert m,line
        assert int(m[1])==i
        xs=tuple(map(int,m[6].split(',')))
        advance(int(m[4]))
        assert q==0 and h in ones and all(x>=h for x in ones)
        word=encode(xs)
        assert {h+j+1 for j,b in enumerate(word) if b=='1'}==ones-{h},(i,t,h)
    print('primitive root/clock equality:',limit,'roots,',t,'primitive moves')

if __name__=='__main__':
    finite_map_check()
    if len(sys.argv)>1:primitive_check(sys.argv[1])
