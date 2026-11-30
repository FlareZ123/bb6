"""Replay fixed arbitrary-tail sweep recipes and emit Lean proof, no search."""
import json,sys
from pathlib import Path
from dataclasses import dataclass
@dataclass(frozen=True)
class Rep:
    word:str

def norm(xs):
    out=[]
    for x in xs:
        if isinstance(x,str):
            if not x:continue
            if out and isinstance(out[-1],str):out[-1]+=x
            else:out.append(x)
        else:out.append(x)
    return tuple(out)
def front(x):return x[0] if x and isinstance(x[0],str) else ''
def head(x):
    if not x:return '0'
    assert isinstance(x[0],str),('read symbolic',x)
    return x[0][0]
def tail(x):
    if not x:return ()
    assert isinstance(x[0],str),('pop symbolic',x)
    return norm([x[0][1:],*x[1:]])
def step(p,z):
    q,l,r=z;v=p[2*q+int(head(l))];assert v not in (0,25)
    w=v-1;q=w>>2;z=str((w>>1)&1)
    if w&1:return q,norm([head(r)+z,*tail(l)]),tail(r)
    return q,tail(l),norm([z,*r])
def shift(x):return norm([y for s in x for y in ([s.word,s] if isinstance(s,Rep) else [s])])
def bit(b):return 'true' if b=='1' else 'false'
def lit(s):return '['+','.join(map(bit,s))+']'
def expr(x):return ' ++ '.join(lit(s) if isinstance(s,str) else f'rep {lit(s.word)} n' for s in x) or '[]'
def state(z):return f'⟨{z[0]},{expr(z[1])},{expr(z[2])}⟩'
def unpack(xs):
    fixed=[''];blocks=[]
    for x in xs:
        if isinstance(x,Rep):blocks.append(x.word);fixed.append('')
        else:fixed[-1]+=x
    return tuple(fixed),tuple(blocks)
def pack(t):
    f,b=t
    return norm([v for x,y in zip(f,b) for v in [x,Rep(y)]]+[f[-1]])
def rotate(t,i):
    f,b=t;w=b[i]
    assert w and f[i+1] and f[i+1][0]==w[0],(t,i)
    v=w[0]
    return f[:i]+(f[i]+v,f[i+1][1:])+f[i+2:],b[:i]+(w[1:]+v,)+b[i+1:]
def align_proof(name,left,right):
    a,b=unpack(left),unpack(right)
    assert len(a[1])==len(b[1])
    L=[];R=[]
    for i in range(len(a[1])):
        assert len(a[1][i])==len(b[1][i])
        while len(a[0][i])<len(b[0][i]):
            u=rotate(a,i);L.append((a,u,i,True));a=u
        while len(b[0][i])<len(a[0][i]):
            u=rotate(b,i);R.append((u,b,i,False));b=u
        assert a[0][i]==b[0][i] and a[1][i]==b[1][i]
    assert a==b
    steps=L+R[::-1]
    assert steps
    out=[f'theorem {name} (n : Nat) : ({expr(left)} : List Bool) = {expr(right)} := by','  calc']
    for j,(x,y,i,fwd) in enumerate(steps):
        f,w=x if fwd else y
        pre=pack((f[:i+1],w[:i]))
        post=pack(((f[i+1][1:],)+f[i+2:],w[i+1:]))
        v=w[i][0];old=w[i];new=old[1:]+v
        h=f'cut_eq ({expr(pre)}) {lit(v)} {lit(old)} {lit(new)} ({expr(post)}) (by rfl) n'
        if not fwd:h=f'({h}).symm'
        out += [f'    {expr(pack(x)) if j==0 else "_"} = {expr(pack(y))} := by',
            f'      simpa only [List.append_assoc,List.append_nil,List.nil_append,List.cons_append] using {h}']
    return out
def emit_row(row,local):
    i,p,entry,q,l,r,actions,*cuts=row
    start=(q,norm(x if isinstance(x,str) else Rep(x[0]) for x in l),norm(x if isinstance(x,str) else Rep(x[0]) for x in r));z=start
    out=[f'namespace Row{i}','def table : PartialMachine := fun (q,b) => match q.val,b with']
    for j,v in enumerate(p):
        if v==25:continue
        w=v-1; result='some none' if not v else f'some (some ⟨{bit(str((w>>1)&1))},{bit(str(w&1))},{w>>2}⟩)'
        out.append(f'  | {j//2},{bit(str(j%2))} => {result}')
    out+=['  | _,_ => none',f'def family (n : Nat) : Z0 := {state(start)}',f'theorem seed : run0 table {entry} ⟨0,[],[]⟩ = some (family 0) := by decide +kernel']
    costs=[];slope=constant=0
    for j,a in enumerate(actions):
        src=z
        if isinstance(a,int):
            for _ in range(a):z=step(p,z)
            c=str(a);constant+=a;proof='  rfl'
        else:
            d,alen,blen,O,k=a;q,l,r=z;aa,bb=(l,r) if d=='L' else (r,l)
            ap=front(aa);assert len(ap)==alen
            ai=1 if ap else 0;I=aa[ai].word;at=aa[ai+1:]
            b=front(bb);assert blen<=len(b);bp=b[:blen];bt=norm([b[blen:],*bb[1:]]) if b else bb
            l0,r0=(norm([ap+I,Rep('?')]),norm([bp,Rep('!')])) if d=='L' else (norm([bp,Rep('!')]),norm([ap+I,Rep('?')]))
            temp=(q,l0,r0)
            for _ in range(k):temp=step(p,temp)
            ea,eb=norm([ap,Rep('?')]),norm([bp+O,Rep('!')]);assert temp==((q,ea,eb) if d=='L' else (q,eb,ea)),(i,j,temp)
            na,nb=norm([ap,*at]),norm([bp,Rep(O),*bt]);z=(q,na,nb) if d=='L' else (q,nb,na)
            lp,rp,L,R=(ap,bp,at,bt) if d=='L' else (bp,ap,bt,at)
            c=f'{k}*n';slope+=k
            proof=f'  simpa only [List.append_assoc,List.append_nil,List.nil_append,List.cons_append] using\n    (sweep{d} table {q} {lit(lp)} {lit(rp)} {lit(I)} {lit(O)} {k} (by intro L R; rfl) n ({expr(L)}) ({expr(R)}))'
        costs.append(c);out += [f'theorem h{j} (n : Nat) : run0 table ({c}) {state(src)} = some {state(z)} := by',proof]
    target=(start[0],shift(start[1]),shift(start[2]))
    assert z[0]==target[0]
    cutproof=[]
    for k in (1,2):
        if z[k]!=target[k]:
            name=f'heTape{k}'
            out+=align_proof(name,z[k],target[k])
            cutproof.append(f'    rw [{name} n]')
    out += [f'theorem grow (n : Nat) : run0 table ({slope}*n+{constant}) (family n) = some (family (n+1)) := by','  have h := h0 n']
    for j in range(1,len(actions)):out.append(f'  have h := join0 h (h{j} n)')
    out += [f'  have hc : {" + ".join(costs)} = {slope}*n+{constant} := by omega','  rw [hc] at h',f'  have he : ({state(z)} : Z0) = family (n+1) := by',*cutproof,'    simp only [family,rep,List.append_assoc,List.cons_append] <;> rfl','  rw [he] at h','  exact h']
    if not local:
        arr='#['+','.join(map(str,p))+']'
        out += [f'theorem table_eq : table = fromCodes {arr} := by','  funext s; rcases s with ⟨q,b⟩','  have h : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by','    have hq := q.isLt; omega','  rcases h with h|h|h|h|h|h <;> subst q <;> cases b <;> rfl',f'theorem never (m : Machine) (hm : compatible (fromCodes {arr}) m) : NeverHalts m := by','  rw [← table_eq] at hm',f'  exact never_of_growth table family {entry} (fun n => {slope}*n+{constant}) seed (by intro n; omega) grow m hm','#print axioms never']
    else:out += ['#print axioms seed','#print axioms grow']
    out += [f'end Row{i}',''];return '\n'.join(out)
def main():
    local='--local' in sys.argv
    rows=json.loads(Path(sys.argv[1]).read_text())
    branch=int(sys.argv[sys.argv.index('--branch')+1]) if '--branch' in sys.argv else 14
    ns='BB6.Agent48E4B14MultiSweep' if branch==14 else f'BB6.Agent48E4B{branch}Sweep'
    out=['import '+('SweepModel' if local else ('E4B14Sweep' if branch==14 else 'SweepPumping\nimport Box11BranchCore')),'namespace '+ns,'open BB6Coverage BB6Coverage.Agent31Pump'+('' if local else ' BB6.Agent49Box6 BB6.Agent48Box11Branch'),'set_option maxRecDepth 100000','set_option maxHeartbeats 0']
    if branch!=14:out.append("theorem commute_rep (p d q : List Bool) (h : p ++ d = d ++ q) (n : Nat) :\n    rep p n ++ d = d ++ rep q n := by\n  induction n with\n  | zero => simp [rep]\n  | succ n ih =>\n    simp only [rep, List.append_assoc, ih, ← List.append_assoc p d (rep q n), h]\n\ntheorem cut_eq (pre d p q post : List Bool) (h : p ++ d = d ++ q) (n : Nat) :\n    pre ++ rep p n ++ (d ++ post) = (pre ++ d) ++ rep q n ++ post := by\n  calc\n    _ = pre ++ (rep p n ++ d) ++ post := by simp only [List.append_assoc]\n    _ = _ := by rw [commute_rep p d q h n]; simp only [List.append_assoc]\n")
    out += [emit_row(row,local) for row in rows]
    if not local:
        out += ['def bank : List NeverRow := '+('BB6.Agent48E4B14Sweep.bank ++ ' if branch==14 else '')+'[']
        for i,p,*_ in rows:out.append('  ⟨fromCodes #['+','.join(map(str,p))+f'],Row{i}.never⟩'+(',' if i!=rows[-1][0] else ''))
        out += [']','theorem bank_sound (B : Nat) (p : PartialMachine) (h : ext bank p = true)','    (m : Machine) (hm : compatible p m) : BB6Coverage.DecidedBelow B m :=','  ext_sound bank B p h m hm','#print axioms bank_sound']
        roster=json.loads(Path(sys.argv[1]).with_name('e4b14-unresolved.json').read_text()) if branch==14 else [r[1] for r in rows]
        assert (branch!=14 or len(roster)==24) and all(p.count(25)==1 for p in roster) and len(set(map(tuple,roster)))==len(roster)
        for j,p in enumerate(roster):
            out += [f'theorem residual{j} : ext bank (fromCodes #[{",".join(map(str,p))}]) = true := by decide +kernel']
    out += ['end '+ns,''];Path(sys.argv[2]).write_text('\n'.join(out))
if __name__=='__main__':main()
