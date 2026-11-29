"""Six-cell carry-return certificates for five 12/19 residuals.
The generator discovers finite atoms, not trusted proofs. Lean checks every atom.
"""
import sys
from pathlib import Path
from collections import deque
import sweep_synth as s
ROWS=[
(8,24,11,1,13,13,12,19,2,9,4,-1),
(8,24,11,4,13,13,12,19,2,9,4,-1),
(8,22,11,4,13,13,12,19,2,9,3,-1),
(8,22,11,4,13,13,12,19,6,9,3,-1),
(8,24,11,4,13,13,12,19,6,9,4,-1)]
U=(-1,)
w=lambda x:tuple(map(int,x))
C=w('111111');P0=w('001001')
word0=s.word
def word(xs):
    if -1 in xs:
        assert xs[-1]==-1 and xs.count(-1)==1
        return '('+word0(xs[:-1])+'++R)' if xs[:-1] else 'R'
    return word0(xs)
s.word=word
def step(row,c):
    if c.l.fixed[0] and c.l.fixed[0][0]<0:return None
    if c.r.fixed[0] and c.r.fixed[0][0]<0:
        if not c.l.fixed[0] and c.l.blocks:return None
        i=2*c.q+(c.l.fixed[0][0] if c.l.fixed[0] else 0);a=row[i]
        if a>0 and (a-1)&1:return None
    return s.step(row,c)
def find_between(row,f,target,base,slope,maxnodes=50000):
    todo=deque([(f,0,0,())]);seen={(f,0,0)}
    while todo and len(seen)<maxnodes:
        c,a,b,path=todo.popleft()
        if a==base and b==slope and s.equivalent(c,target):return path,c,target
        def add(d,da,db,op):
            if d is None or a+da>base or b+db>slope:return
            k=(d,a+da,b+db)
            if k not in seen:seen.add(k);todo.append((d,a+da,b+db,path+((c,d,op),)))
        for d,op in s.macros(row,c,20,120):
            if any(-1 in v for v in op[2:6]):continue
            add(d,0,op[1],op)
        add(step(row,c),1,0,('step',1))
    raise RuntimeError(('no carry-return path',row))
def pdef(row):
    out='def p : PartialMachine := fun s =>\n  match s.1.val,s.2 with\n'
    for j,a in enumerate(row):
        if a<0:continue
        out+=f'  | {j//2},{str(bool(j%2)).lower()} => some (some ⟨{str(bool((a-1)&2)).lower()},{str(bool((a-1)&1)).lower()},{(a-1)>>2}⟩)\n'
    return out+'  | _,_ => none\n'
def pathproof(name,r,q,a,b,base,slope=6):
    f=s.Config(q,s.Tape(((1,)*(len(C)+1),(0,)),(C,)),s.Tape.plain(a))
    g=s.Config(q,s.Tape.plain((1,0)),s.Tape((P0,b),(P0,)))
    path,end,target=find_between(r,f,g,base+slope,slope)
    ops=[]
    for x,y,op in path:
        if op[0]=='step' and ops and ops[-1][2][0]=='step':
            z,_,oo=ops[-1];ops[-1]=(z,y,('step',oo[1]+1))
        else:ops.append((x,y,op))
    par=' (R : List Bool)' if -1 in a else ''
    out=''
    for j,(x,y,op) in enumerate(ops):
        if op[0]=='step':continue
        side,t,dp,sp,I,O,L,R=op;lp,rp=(sp,dp) if side=='L' else (dp,sp)
        lhs=f'⟨{x.q},{word(lp)}++'+(f'{word(I)}++L' if side=='L' else 'L')+f',{word(rp)}++'+(f'{word(I)}++R' if side=='R' else 'R')+'⟩'
        rhs=f'⟨{x.q},{word(lp)}++'+(f'{word(O)}++L' if side=='R' else 'L')+f',{word(rp)}++'+(f'{word(O)}++R' if side=='L' else 'R')+'⟩'
        out+=f'theorem {name}Atom{j} (L R : List Bool) : run0 p {t} {lhs} = some {rhs} := by rfl\n'
    for label,x,y in [('L',end.l,target.l),('R',end.r,target.r)]:
        if x!=y:out+=s.alignment(name+'Align'+label,x,y).replace('(k : Nat) :','(k : Nat)'+par+' :')
    out+=f'theorem {name} (k : Nat){par} : run0 p ({base}+{slope}*k) (carry k ({word(a)})) = some (ret (rep P0 k++{word(b)})) := by\n  cases k with\n  | zero => rfl\n  | succ k =>\n'
    times=[]
    for j,(x,y,op) in enumerate(ops):
        if op[0]=='step':
            t=op[1];times.append(str(t));out+=f'    have h{j} : run0 p {t} {s.conf(x)} = some {s.conf(y)} := by rfl\n'
        else:
            side,t,dp,sp,I,O,L,R=op;lp,rp=(sp,dp) if side=='L' else (dp,sp);tailL,tailR=(R,L) if side=='L' else (L,R)
            times.append(f'{t}*k');out+=f'    have h{j} : run0 p ({t}*k) {s.conf(x)} = some {s.conf(y)} := by\n      simpa only [List.append_assoc,List.nil_append,List.append_nil,List.cons_append] using sweep{side} p {x.q} {word(lp)} {word(rp)} {word(I)} {word(O)} {t} {name}Atom{j} k ({s.tape(tailL)}) ({s.tape(tailR)})\n'
    ex='h0'
    for j in range(1,len(ops)):ex=f'join0 ({ex}) h{j}'
    out+=f'    have H := {ex}\n'
    for label,x,y in [('L',end.l,target.l),('R',end.r,target.r)]:
        if x!=y:out+=f'    rw [{name}Align{label} k'+(' R' if par else '')+'] at H\n'
    out+=f'    simpa only [carry,ret,P0,C,rep,List.append_assoc,List.cons_append,List.nil_append,show {"+".join(times)}={base}+{slope}*(k+1) by omega] using H\n'
    return out
def emit(j,r):
    q=0 if j<3 else 1;P1=w('001011' if q==0 else '011001');cost=[10,6,8,8,6][j]
    a,b,c=[14,12,14,6,6][j],[12,12,16,13,13][j],[23,19,21,6,6][j]
    e=22 if j==3 else 18
    out=f'namespace R{j}\n'+pdef(r)+f'''def C : List Bool := {word(C)}
def P0 : List Bool := {word(P0)}
def P1 : List Bool := {word(P1)}
def ret (R : List Bool) : Z0 := ⟨{q},[true,false],R⟩
def carry (k : Nat) (R : List Bool) : Z0 := ⟨{q},[true]++rep C k++[false],R⟩
inductive Digits : List Bool → Prop where
  | terminal : Digits [false,true]
  | short : Digits [false,false,true,false,true]
'''+('  | shortOne : Digits [false,true,true,false,true]\n' if q else '')+'''  | zero {R : List Bool} : Digits R → Digits (P0++R)
  | one {R : List Bool} : Digits R → Digits (P1++R)
theorem prefixDigits (k : Nat) (R : List Bool) (h : Digits R) : Digits (rep P0 k++R) := by
  induction k with
  | zero => exact h
  | succ k ih => exact Digits.zero ih
'''
    out+=f'theorem first : run0 p 7 ⟨0,[],[]⟩ = some (ret [false,true]) := by rfl\n'
    out+=f'theorem carryOne (k : Nat) (R : List Bool) : run0 p {cost} (carry k (P1++R)) = some (carry (k+1) R) := by rfl\n'
    cases=[('flipZero',P0+U,P1+U,a),('flipEnd',w('01'),w('00101'),b),('flipShort',w('00101'),w('00100101' if q==0 else '01101'),c)]
    if q:cases.append(('flipShortOne',w('01101'),w('00100101'),e))
    for name,x,y,base in cases:out+=pathproof(name,r,q,x,y,base)
    out+='''theorem carry_return (R : List Bool) (h : Digits R) (k : Nat) :
    ∃ t S, 0<t ∧ Digits S ∧ run0 p t (carry k R) = some (ret S) := by
  induction h generalizing k with
'''
    out+=f'  | terminal => exact ⟨{b}+6*k,_,by omega,prefixDigits k _ Digits.short,flipEnd k⟩\n  | short => exact ⟨{c}+6*k,_,by omega,prefixDigits k _ '+('Digits.shortOne' if q else '(Digits.zero Digits.terminal)')+',flipShort k⟩\n'
    if q:out+=f'  | shortOne => exact ⟨{e}+6*k,_,by omega,prefixDigits k _ (Digits.zero Digits.terminal),flipShortOne k⟩\n'
    out+=f'''  | @zero R h ih => exact ⟨{a}+6*k,_,by omega,prefixDigits k _ (Digits.one h),flipZero k R⟩
  | @one R h ih =>
    obtain ⟨t,S,ht,hS,hr⟩ := ih (k+1)
    exact ⟨{cost}+t,S,by omega,hS,join0 (carryOne k R) hr⟩
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_return p (fun z => ∃ R, Digits R ∧ z=ret R) 7 ?_ ?_ m hm
  · exact ⟨ret [false,true],⟨_,Digits.terminal,rfl⟩,first⟩
  · intro z hz
    obtain ⟨R,h,rfl⟩ := hz
    obtain ⟨t,S,ht,hS,hr⟩ := carry_return R h 0
    exact ⟨t,ret S,ht,⟨S,hS,rfl⟩,hr⟩
#print axioms carry_return
#print axioms never
end R{j}
'''
    return out
RADIX4_ROWS=[
(8,-1,11,24,13,13,12,19,22,10,11,4),
(8,-1,11,24,13,13,12,19,22,12,15,4),
(8,-1,11,24,13,13,12,19,22,12,11,4),
(8,-1,11,24,13,13,12,19,22,10,15,4)]
def emit_radix4(j,r):
    q=5;slope=[15,9,9,15][j];two=[12,12,10,16][j]
    out=f'namespace Q{j}\n'+pdef(r)+f'''def C : List Bool := {word(C)}
def P0 : List Bool := {word(P0)}
def ret (R : List Bool) : Z0 := ⟨5,[true,false],R⟩
def carry (k : Nat) (R : List Bool) : Z0 := ⟨5,[true]++rep C k++[false],R⟩
inductive Digits : List Bool → Prop where
  | empty : Digits []
  | terminal : Digits [false,true]
  | digit (a b : Bool) {{R : List Bool}} : Digits R → Digits (false::a::b::R)
theorem prefixDigits (k : Nat) (R : List Bool) (h : Digits R) : Digits (rep P0 k++R) := by
  induction k with
  | zero => exact h
  | succ k ih => exact Digits.digit false false ih
theorem first : run0 p 7 ⟨0,[],[]⟩ = some (ret [false,true]) := by rfl
theorem carryMax (k : Nat) (R : List Bool) : run0 p 3 (carry k (false::true::true::R)) = some (carry (k+1) R) := by rfl
'''
    cases=[('flipZero',w('000')+U,w('010')+U,6),('flipOne',w('010')+U,w('001')+U,two),('flipTwo',w('001')+U,w('011')+U,6),('flipEnd',w('01'),w('001'),two),('flipEmpty',(),w('01'),6)]
    for name,a,b,base in cases:out+=pathproof(name,r,q,a,b,base,slope)
    out+=f'''theorem carry_return (R : List Bool) (h : Digits R) (k : Nat) :
    ∃ t S, 0<t ∧ Digits S ∧ run0 p t (carry k R) = some (ret S) := by
  induction h generalizing k with
  | empty => exact ⟨6+{slope}*k,_,by omega,prefixDigits k _ Digits.terminal,flipEmpty k⟩
  | terminal => exact ⟨{two}+{slope}*k,_,by omega,prefixDigits k _ (Digits.digit false true Digits.empty),flipEnd k⟩
  | @digit a b R h ih =>
    cases a <;> cases b
    · exact ⟨6+{slope}*k,_,by omega,prefixDigits k _ (Digits.digit true false h),flipZero k R⟩
    · exact ⟨6+{slope}*k,_,by omega,prefixDigits k _ (Digits.digit true true h),flipTwo k R⟩
    · exact ⟨{two}+{slope}*k,_,by omega,prefixDigits k _ (Digits.digit false true h),flipOne k R⟩
    · obtain ⟨t,S,ht,hS,hr⟩ := ih (k+1)
      exact ⟨3+t,S,by omega,hS,join0 (carryMax k R) hr⟩
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := by
  apply never_of_return p (fun z => ∃ R, Digits R ∧ z=ret R) 7 ?_ ?_ m hm
  · exact ⟨ret [false,true],⟨_,Digits.terminal,rfl⟩,first⟩
  · intro z hz
    obtain ⟨R,h,rfl⟩ := hz
    obtain ⟨t,S,ht,hS,hr⟩ := carry_return R h 0
    exact ⟨t,ret S,ht,⟨S,hS,rfl⟩,hr⟩
#print axioms carry_return
#print axioms never
end Q{j}
'''
    return out
def generate(out):
    global C,P0
    C=w('111111');P0=w('001001')
    header=s.HEADER.replace('import SweepPumping','import Box27ReturnInvariant').replace('namespace BB6.Agent49.Box27LinearSweeps','namespace BB6.Agent49.Box27D12V19Counters')
    text=header+''.join(emit(j,r) for j,r in enumerate(ROWS))
    C=w('111');P0=w('000')
    text+=''.join(emit_radix4(j,r) for j,r in enumerate(RADIX4_ROWS))
    Path(out).write_text(text+'end BB6.Agent49.Box27D12V19Counters\n')
if __name__=='__main__':generate(sys.argv[1])
