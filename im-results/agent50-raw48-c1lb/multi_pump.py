"""Untrusted multiblock sweep discovery; output is a proof in SweepPumping.
Several growing runs can share n. A transfer preserves every other repeat
in its arbitrary untouched tails; no new kernel axiom is needed.
"""
from dataclasses import dataclass
from collections import deque
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'agent31-three-hole-tnf'))
from generate_sweeps import parse, local, bits, app, tab, SIMP

# A segment is (literal bits, repeated n times?). Normalize literal neighbors.
def mk(*parts):
    out=[]
    for part in parts:
        for s,rep in part:
            if not s:continue
            if out and not rep and not out[-1][1]:out[-1]=(out[-1][0]+s,False)
            else:out.append((s,rep))
    return tuple(out)
def fixed(s):return ((s,False),) if s else ()
def repeat(s,param='n'):return ((s,param),)
def head(w):
    if not w:return '0'
    if w[0][1]:raise ValueError('opaque')
    return w[0][0][0]
def tail(w):
    if not w:return ()
    if w[0][1]:raise ValueError('opaque')
    return mk(fixed(w[0][0][1:]),w[1:])
def prefix(w):return w[0][0] if w and not w[0][1] else ''
def drop_prefix(w):return w[1:] if prefix(w) else w
def evalword(w,n):return ''.join(s*((n[r] if isinstance(n,dict) else n) if r else 1) for s,r in w)
def expand(w):return mk(*(mk(fixed(s),repeat(s,r)) if r else fixed(s) for s,r in w))
def word(w,n='n'):
    return app(*(f'rep {bits(s)} ({r})' if r else bits(s) for s,r in w))

def normal(w):
    history=[];i=0
    while i<len(w):
        s,r=w[i]
        if r and i and not w[i-1][1] and w[i-1][0][-1]==s[-1]:
            pre=w[i-1][0][:-1]; b=s[-1]; P=s[:-1]
            left=mk(w[:i-1],fixed(pre));right=w[i+1:]
            nxt=mk(left,repeat(b+P,r),fixed(b),right)
            history.append((w,nxt,left,right,P,b,r));w=nxt;i=0
        else:i+=1
    return w,history
@dataclass(frozen=True)
class Cfg:
    q:int;l:tuple;r:tuple
    def norm(self):return self.q,normal(self.l)[0],normal(self.r)[0]

def step(p,c):
    a=p[2*c.q+int(head(c.l))]
    if a=='---':raise ValueError('hole')
    q,w=ord(a[2])-65,a[0]
    if a[1]=='R':return Cfg(q,mk(fixed(head(c.r)+w),tail(c.l)),tail(c.r))
    return Cfg(q,tail(c.l),mk(fixed(w),c.r))

def transfers(p,c):
    for side in ['L','R']:
        active,other=(c.l,c.r) if side=='L' else (c.r,c.l)
        ap,op=prefix(active),prefix(other);ar,orr=drop_prefix(active),drop_prefix(other)
        if not ar or not ar[0][1]:continue
        I,param=ar[0];at=ar[1:]
        for j in range(min(len(op),32)+1):
            m=local(p,c.q,ap if side=='L' else op[:j],op[:j] if side=='L' else ap,side,I)
            if not m:continue
            k,O=m;ot=mk(fixed(op[j:]),orr);dact=mk(fixed(ap),at);dother=mk(fixed(op[:j]),repeat(O,param),ot)
            d=Cfg(c.q,dact,dother) if side=='L' else Cfg(c.q,dother,dact)
            lp,rp=(ap,op[:j]) if side=='L' else (op[:j],ap)
            L,R=(at,ot) if side=='L' else (ot,at)
            yield ('loop',c,d,k,side,I,O,lp,rp,L,R,param)
            break

def greedy(p,start,target,max_depth=2000):
    goal=target.norm();c=start;hist=[];seen=set()
    for _ in range(max_depth):
        if c.norm()==goal:return hist,c
        if c in seen:return None
        seen.add(c);opts=list(transfers(p,c))
        if opts:x=opts[0]
        else:
            try:x=('step',c,step(p,c),1)
            except ValueError:return None
        hist.append(x);c=x[2]
    return None

def find(p,start,target,max_states=20000,max_depth=600):
    goal=target.norm();todo=deque([(start,0)]);prev={start:None};n=0
    while todo and n<max_states:
        c,depth=todo.popleft();n+=1
        if c.norm()==goal:
            hist=[];end=c
            while prev[c] is not None:
                x=prev[c];hist.append(x);c=x[1]
            return hist[::-1],end
        if depth>=max_depth:continue
        options=list(transfers(p,c))
        try:options.append(('step',c,step(p,c),1))
        except ValueError:pass
        for x in options:
            d=x[2]
            if d in prev:continue
            prev[d]=x;todo.append((d,depth+1))
    return None

def cfg(c,n='n'):return f'⟨{c.q},{word(c.l,n)},{word(c.r,n)}⟩'
def config(q,l,r):return f'⟨{q},{l},{r}⟩'
def wordeq(name,a,b,params=('n',)):
    lhs=word(a) if a else '([] : List Bool)';binder=' '.join(params);ls=[f'theorem {name} ({binder} : Nat) : {lhs} = {word(b)} := by']
    if a==b:return '\n'.join(ls+['  rfl'])
    na,x=normal(a);nb,y=normal(b);assert na==nb,(na,nb)
    ls.append('  calc')
    for _,v,pre,suf,P,z,param in x:
        ls.append(f'    _ = {word(v)} := by simpa only [{SIMP}] using moveCut ({word(pre)}) ({word(suf)}) {bits(P)} {str(z=="1").lower()} {param}')
    for v,_,pre,suf,P,z,param in reversed(y):
        ls.append(f'    _ = {word(v)} := by symm; simpa only [{SIMP}] using moveCut ({word(pre)}) ({word(suf)}) {bits(P)} {str(z=="1").lower()} {param}')
    return '\n'.join(ls)

def generate(idx,p,entry,start,target,result):
    hist,last=result;ls=[f'namespace M{idx}',tab(p),f'def family (n : Nat) : Z0 := {cfg(start)}',f'theorem entry : run0 table {entry} ⟨0,[],[]⟩ = some (family 0) := by rfl'];seg=[];i=0
    while i<len(hist):
        x=hist[i]
        if x[0]=='step':
            j=i+1
            while j<len(hist) and hist[j][0]=='step':j+=1
            seg.append(('fixed',x[1],hist[j-1][2],j-i));i=j
        else:seg.append(x);i+=1
    costs=[]
    for j,x in enumerate(seg):
        typ,c,d,k=x[:4]
        if typ=='fixed':
            ls.append(f'theorem phase{j} (n : Nat) : run0 table {k} {cfg(c)} = some {cfg(d)} := by rfl');costs.append(str(k));continue
        _,_,_,k,side,I,O,lp,rp,L,R,param=x
        assert param=='n'
        if side=='L':
            src=config(c.q,app(bits(lp),bits(I),'L'),app(bits(rp),'R'));dst=config(c.q,app(bits(lp),'L'),app(bits(rp),bits(O),'R'))
        else:
            src=config(c.q,app(bits(lp),'L'),app(bits(rp),bits(I),'R'));dst=config(c.q,app(bits(lp),bits(O),'L'),app(bits(rp),'R'))
        ls.append(f'theorem local{j} (L R : List Bool) : run0 table {k} {src} = some {dst} := by rfl')
        ls.append(f'theorem phase{j} (n : Nat) : run0 table ({k}*n) {cfg(c)} = some {cfg(d)} := by\n  simpa only [{SIMP}] using sweep{side} table {c.q} {bits(lp)} {bits(rp)} {bits(I)} {bits(O)} {k} local{j} n ({word(L)}) ({word(R)})');costs.append(f'{k}*n')
    ls.extend((wordeq('finalL',last.l,target.l),wordeq('finalR',last.r,target.r)))
    a=sum(x[3] for x in seg if x[0]=='fixed');b=sum(x[3] for x in seg if x[0]=='loop');proof=f'theorem growth (n : Nat) : run0 table ({a}+{b}*n) (family n) = some (family (n+1)) := by\n';join='(phase0 n)'
    for j in range(1,len(seg)):join=f'(join0 {join} (phase{j} n))'
    proof+=f'  have H := {join}\n'
    for name,w,v in [('finalL',last.l,target.l),('finalR',last.r,target.r)]:
        if w!=v:proof+=f'  rw [{name} n] at H\n'
    proof+=f"  rw [show {'+'.join(costs)}={a}+{b}*n by omega] at H\n  simpa only [family,rep,{SIMP}] using H";ls.append(proof)
    ls.append(f'theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=\n  never_of_growth table family {entry} (fun n => {a}+{b}*n) entry (by intro n; omega) growth m hm');ls.append('#print axioms never');ls.append(f'end M{idx}');return '\n\n'.join(ls),(entry,a,b,len(hist))

def write_proof(idx,table,entry,start,output,use_greedy=False):
    p=parse(table);target=Cfg(start.q,expand(start.l),expand(start.r));res=greedy(p,start,target) if use_greedy else find(p,start,target)
    if res is None:print(idx,'no multiblock proof',flush=True);return False
    code,info=generate(idx,p,entry,start,target,res);print(idx,info,flush=True)
    Path(output).write_text('import SweepPumping\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option linter.unusedVariables false\nnamespace BB6.Agent50Raw48Multi\nopen BB6Coverage BB6Coverage.Agent31Pump\n\n'+code+'\nend BB6.Agent50Raw48Multi\n');return True

if __name__=='__main__':
    out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
    assert write_proof(478,'1RB1LE_1RC1RB_0RD0RA_1LD1LC_1LA0LF_---1LB',43,Cfg(1,mk(fixed('01111111'),repeat('11'),fixed('01'),repeat('1')),()),out/'Raw48Counter0RA478.lean')
    assert write_proof(33,'1RB0LE_1RC0LF_0RD0RA_1LD1LC_1LA1RE_---1LB',231,Cfg(4,(),mk(fixed('010111111'),repeat('11'),fixed('0110'),repeat('0'),fixed('1101100'))),out/'Raw48Counter0RA33.lean')
    assert write_proof(410,'1RB1LA_1RC1RE_0RD0LA_1LD1LC_0RF1RD_---1RE',44,Cfg(0,(),mk(fixed('111111'),repeat('11'),fixed('01'),repeat('1'))),out/'Raw48Counter0LA410.lean')
    assert write_proof('0RE123','1RB1LE_1RC1RB_0RD0RE_1LD1LC_---0LF_1LA1LF',31,Cfg(0,(),mk(fixed('111'),repeat('1'),fixed('01100'),repeat('0'))),out/'Raw48Counter0RE123.lean')
    assert write_proof('0LE36','1RB0RE_1RC---_0RD0LE_1LD1LC_0LF1RF_0RA0LE',20,Cfg(3,mk(fixed('001101'),repeat('001'),fixed('00110'),repeat('10')),()),out/'Raw48Counter0LE36.lean')
    assert write_proof('1LA410','1RB1LE_1RC0RC_0RD1LA_1LD1LC_---0LF_0RF1RB',42,Cfg(2,mk(fixed('0011111'),repeat('1'),fixed('00'),repeat('0')),()),out/'Raw48Counter1LA410.lean')
    assert write_proof('1RA17','1RB0LC_1RC0LE_0RD1RA_1LD1LC_---0LF_0RF1LB',51,Cfg(3,mk(fixed('001111111111'),repeat('111'),fixed('00'),repeat('0')),()),out/'Raw48Counter1RA17.lean')
    assert write_proof('0LE108','1RB---_1RC0RF_0RD0LE_1LD1LC_0LF1LE_1RA0LE',52,Cfg(5,(),mk(fixed('010010'),repeat('010'),fixed('00100'),repeat('0'),fixed('11'))),out/'Raw48Counter0LE108.lean')
    assert write_proof('0RE108','1RB---_1RC0RC_0RD0RE_1LD1LC_1RA0LF_0LE1LF',129,Cfg(4,(),mk(fixed('011110'),repeat('011110011110'),fixed('00100'),repeat('111100'),fixed('01111'))),out/'Raw48Counter0RE108.lean',use_greedy=True)
    assert write_proof('0LE3243','1RB1RA_1RC0RA_0RD0LE_1LD1LC_1RE1LF_---1LB',35,Cfg(3,mk(fixed('001111'),repeat('01'),fixed('0111010'),repeat('10')),()),out/'Raw48Counter0LE3243.lean')
    assert write_proof('1LE559','1RB---_1RC1LF_0RD1LE_1LD1LC_0LF0LE_1RA0RF',61,Cfg(3,mk(fixed('00111000000000'),repeat('0000'),fixed('10'),repeat('0')),()),out/'Raw48Counter1LE559.lean')
