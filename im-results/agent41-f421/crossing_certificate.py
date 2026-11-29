"""Compressed F421 zero-boundary witness generator (no expanded tape)."""
from collections import deque
from dataclasses import dataclass
import sys
sys.set_int_max_str_digits(0)

RULES={'10':'01','110':'011','010':'101'}

def push(w,p,n=1):
    if n==0:return
    assert n>0
    if len(p)==2 and w and w[-1][0]==p:w[-1]=(p,w[-1][1]+n)
    else:w.append((p,n))

class Pack:
    def __init__(self):self.w=[];self.bit=''
    def emit(self,p,n=1):
        if not n:return
        if len(p)==1:
            assert n==1
            if self.bit:push(self.w,self.bit+p);self.bit=''
            else:self.bit=p
        elif self.bit:
            push(self.w,self.bit+p[0]);push(self.w,p[::-1],n-1);self.bit=p[1]
        else:push(self.w,p,n)
    def finish(self):
        return self.w+([(self.bit,1)] if self.bit else [])

def pack(w):
    out=Pack()
    for p,n in w:out.emit(p,n)
    return out.finish()

def reverse(w):return [(p[::-1],n) for p,n in reversed(w)]
def rightpack(w):return reverse(pack(reverse(w)))

class Cursor:
    def __init__(self,w):self.w=deque((p,n) for p,n in w if n);self.buf=''
    def pop(self):
        if self.buf:
            b=self.buf[0];self.buf=self.buf[1:];return b
        p,n=self.w.popleft()
        if n>1:self.w.appendleft((p,n-1))
        self.buf=p[1:];return p[0]
    def peek(self):
        s=self.buf
        for p,n in self.w:
            if len(s)>=3:break
            s+=(p*min(n,3))[:3-len(s)]
        return s
    def manyA(self):
        # At token boundary: consume maximal aligned 10 pairs. A dangling
        # 1 can be followed by a repeated 01 run, which flips phase.
        n=0
        while self.peek().startswith('10'):
            if not self.buf and self.w and self.w[0][0]=='10':
                _,k=self.w.popleft();n+=k;continue
            if self.buf=='1' and self.w and self.w[0][0]=='01':
                _,k=self.w.popleft();n+=k;continue
            assert self.pop()+self.pop()=='10';n+=1
        return n
    def suffix(self):return ([(self.buf,1)] if self.buf else [])+list(self.w)

@dataclass
class Ret:
    left:list
    turn:str
    right:list
    odd:bool
    suffix:list
    cost:int
    def streams(self):
        inp=[];out=[('1',1)]
        for c in self.left:
            if isinstance(c,int):push(inp,'10',c);push(out,'01',c)
            else:
                inp+= [(b,1) for b in c];out += [(b,1) for b in RULES[c]]
        inp += [(b,1) for b in self.turn];inp+=self.suffix
        out += [(b,1) for b in ('1' if self.turn=='00' else '10')]
        right=([('1',1)] if self.odd else [])+self.right+[('11' if self.turn=='00' else '10',1)]
        return inp,out,right

def single(w):
    c=Cursor(w);left=[];stream=[('1',1)];L=0
    while True:
        k=c.manyA()
        if k: left.append(k);push(stream,'01',k);L+=2*k
        t=c.peek()
        if t.startswith('00'):turn='00';c.pop();c.pop();finish='1';break
        if t=='011':turn=t;c.pop();c.pop();c.pop();finish='10';break
        assert t in ('110','010'),t
        left.append(t);L+=3
        for _ in range(3):c.pop()
        stream += [(b,1) for b in RULES[t]]
    scan=rightpack(stream+[(b,1) for b in finish]);odd=scan[0]==('1',1)
    if odd:scan=scan[1:]
    end,n=scan[-1];assert end==('11' if turn=='00' else '10')
    right=scan[:-1]+([(end,n-1)] if n>1 else [])
    suffix=rightpack(c.suffix())
    out=[('00' if odd else '10',1)]+[('00' if p=='11' else p,n) for p,n in right]+[('01' if turn=='00' else '10',1)]+suffix
    cost=L+len(turn)+4+sum((6 if p=='01' else 2)*n for p,n in right)
    ret=Ret(left,turn,right,odd,suffix,cost)
    inp,os,rs=ret.streams();assert pack(inp)==pack(w);assert pack(os)==pack(rs)
    return pack(out),ret

@dataclass
class Drain:
    a:int;b:int;rows:list;suffix:list;count:int

def drain(w):
    if len(w)<2 or [p for p,_ in w[:2]]!=['10','01'] or w[1][1]<2:return None
    a,b=w[0][1],w[1][1];rows=[];i=2
    while i<len(w) and w[i][0]=='10':
        j=i+1;mark=j<len(w) and w[j]==('00',1);j+=mark
        if j>=len(w) or w[j][0]!='01' or w[j][1]<2:break
        rows.append((w[i][1],w[j][1],mark));i=j+1
    H=0;final=[]
    for p,q,mark in reversed(rows):
        n=min(p,2*H+int(mark))
        if p<=2*H+int(mark) and p%2!=int(mark):break
        t=(n+int(mark))//2;H+=t;final.append((p-n,q+t,False))
    else:
        if H:
            suff=w[i:];out=[('10',a+2*H),('01',b+H)]
            for p,q,_ in reversed(final):push(out,'10',p);push(out,'01',q)
            for p,n in suff:push(out,p,n)
            return pack(out),Drain(a,b,rows[::-1],suff,H)
        return None
    # Strict skip up to the next P=1 event. This time is computed by exact
    # binary arithmetic, then independently checked by the local plan.
    V=sum(int(e)<<j for j,(_,_,e) in enumerate(rows));k=V
    for j,(p,q,e) in enumerate(rows):
        B=1<<j;k=min(k,V%B+(p-1)*B)
    if not k:return None
    out=[('10',a+2*k),('01',b+k)];visit=k
    for p,q,e in rows:
        assert visit<p
        hits=(visit+int(e))//2
        push(out,'10',p-visit);push(out,'00',(visit+int(e))%2);push(out,'01',q+hits)
        visit-=hits
    assert visit==0
    suff=w[i:]
    for p,n in suff:push(out,p,n)
    return pack(out),Strict(a,b,rows,suff,k)

@dataclass
class Strict:
    a:int;b:int;rows:list;suffix:list;count:int

def seed(path):
    with open(path) as f:
        pairs=[tuple(map(int,l.split())) for l in f]
    assert len(pairs)==8215
    w=[('10',(2<<8217)-1),('01',(3<<8217)-1)]
    for p,q in reversed([(2818045,131073),(6946811,2883586)]+pairs):push(w,'10',p);push(w,'01',q)
    w += [('10',1671166),('00',1),('10',229374)]
    zs=[(49151,835584),(24575,548864),(864254,733183),(661501,776190),(3071,240637),(62975,218623),(64254,88832),(48510,100989),(1726,12352),(1886,27229),(942,8493),(855,8613),(1962,3524),(1108,2528),(42,2621)]
    for z,r in zs:push(w,'01',z);push(w,'10',r)
    w += [('01',1),('10',159),('00',1),('10',355),('11',1),('00',1),('10',112),('11',1),('00',1),('01',1),('00',973)]
    return pack(w)

def trace(path,odd_limit=10):
    """Yield successive states and edges; no need to retain a gigabyte trace."""
    w=seed(path);odd=0;n=0
    yield w,None
    while True:
        d=drain(w)
        if d is None:
            if odd>=odd_limit:break
            w,ret=single(w);n+=1;odd+=ret.odd
            print('return',n,'odd',odd,'runs',len(w),'left',len(ret.left),'right',len(ret.right),flush=True)
            yield w,ret
            w,ret=single(w);n+=1
            assert not ret.odd and ret.turn=='00'
            yield w,ret
        else:
            w,e=d;n+=1
            print(type(e).__name__,n,'odd',odd,'runs',len(w),'rows',len(e.rows),flush=True)
            yield w,e
        assert n<500

def generate(path,odd_limit=10):
    states=[];edges=[]
    for w,e in trace(path,odd_limit):
        states.append(w)
        if e is not None:edges.append(e)
    return states,edges

if __name__=='__main__':
    import argparse,hashlib,pickle,time
    ap=argparse.ArgumentParser()
    ap.add_argument('head_pq')
    ap.add_argument('--dump',help='optional full witness pickle (about 1 GB)')
    ap.add_argument('--final',help='optional final compressed word, including padding')
    args=ap.parse_args()
    t=time.monotonic()
    if args.dump:
        states,edges=generate(args.head_pq)
        with open(args.dump,'wb') as f:pickle.dump((states,edges),f)
        w=states[-1];n=len(edges)
    else:
        for n,(w,e) in enumerate(trace(args.head_pq)):pass
    print('elapsed',time.monotonic()-t,'edges',n)
    assert w[-1]==('00',973)
    digest=hashlib.sha256(''.join(f'{p} {n}\n' for p,n in w[:-1]).encode()).hexdigest()
    print('final digest',digest)
    assert digest=='a74ba0026d9a3d59b37216703669dd8d7c59f552c63cd5fa3c7efd38de75fab2'
    if args.final:
        with open(args.final,'w') as f:
            for p,n in w:f.write(f'{p} {n}\n')
