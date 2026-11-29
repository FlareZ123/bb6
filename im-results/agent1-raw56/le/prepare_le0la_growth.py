#!/usr/bin/env python3
"""Emit two parametric growth proofs from a fixed 17-piece symbolic trace.
The generator is untrusted: Lean verifies every exact step, arbitrary-tail
macro, pumped sweep, entry, word identity and infinite-run consequence.
Usage: prepare_le0la_growth.py GLOBAL.open OUTPUT.lean
"""
from dataclasses import dataclass
from pathlib import Path
import hashlib,sys

@dataclass(frozen=True)
class X:
    word:str

ONES='1'*42
BASE='0000111000000'
TAIL='0000011111111111111111100111111'
A='010'*14
B='100'*14
C='001'*14
MACROS=[(1,5,'11111','1',ONES,A,42),(0,0,'10010','00000',A,ONES,None),
        (1,0,'11111','1',ONES,B,42),(0,4,'00100','00',B,ONES,126),
        (1,2,'11111','1',ONES,C,42),(0,0,'01001','000',C,ONES,126),
        (1,0,'11111','1',ONES,B,42),(0,4,'00100','00',B,ONES,126)]
SPECS=[(828,'1RB0RF_1RC---_0RD1RA_1LD1LE_0LA0LE_1LC0RC',5247,[250,506,622,410,355,586,386,194,215],266),
       (860,'1RB0RF_1RC---_0RD1RA_1LD1LE_0LA0LE_1LE0RC',4529,[212,448,530,374,325,526,350,194,215],238)]

def pop(xs):
    if not xs:return '0',[]
    assert isinstance(xs[0],str), 'raw step touched symbolic block'
    return xs[0],xs[1:]

def raw(tab,c):
    q,l,r=c;a,ll=pop(l);mv=tab[2*q+int(a)]
    assert mv!='---'
    w,d,nq=mv;nq=ord(nq)-65
    if d=='R':b,rr=pop(r);return nq,[b,w]+ll,rr
    return nq,ll,[w]+r

def bits(s):return f'bits "{s}"' if s else '[]'
def tape(xs):
    chunks=[];acc=''
    for a in xs:
        if isinstance(a,X):
            if acc:chunks.append(bits(acc));acc=''
            chunks.append(f'rep ({bits(a.word)}) k')
        else:acc+=a
    if acc:chunks.append(bits(acc))
    return ' ++ '.join(chunks) if chunks else '[]'
def conf(c):return f'⟨{c[0]}, {tape(c[1])}, {tape(c[2])}⟩'

HEADER='''import SweepPumping

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent4Raw56.LE0LAGrowth
open BB6Coverage BB6Coverage.Agent31Pump

def bits (s : String) : List Bool := s.toList.map (· == '1')

theorem replicateAdd (a b : Nat) : List.replicate (a+b) true = List.replicate a true ++ List.replicate b true := by
  induction a with
  | zero => simp
  | succ a ih => rw [show a+1+b=a+b+1 by omega]; simp only [List.replicate_succ,ih,List.cons_append]
theorem onesRep (n : Nat) : rep (bits "111111111111111111111111111111111111111111") n = List.replicate (42*n) true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih,show bits "111111111111111111111111111111111111111111" = List.replicate 42 true by rfl,← replicateAdd]
    congr 1
    omega
theorem joins (a b c : Nat) (tail : List Bool) : List.replicate a true ++ (List.replicate b true ++ (List.replicate c true ++ tail)) = List.replicate (a+b+c) true ++ tail := by
  rw [← List.append_assoc (List.replicate b true),← replicateAdd,← List.append_assoc (List.replicate a true),← replicateAdd]
  rw [Nat.add_assoc]
theorem familyEq (k : Nat) :
    bits "0000111000000111111111111111111111111111111111111111111111111111111111111111111" ++ rep (bits "111111111111111111111111111111111111111111") k ++ bits "1111111111111111111111111111111111111111111111110000011111111111111111100111111" =
    bits "0000111000000111111111111111111111111111111111111" ++ rep (bits "111111111111111111111111111111111111111111") (k+1) ++ bits "1111111111111111111111111111111111110000011111111111111111100111111" := by
  rw [onesRep,onesRep]
  rw [show bits "0000111000000111111111111111111111111111111111111111111111111111111111111111111" = bits "0000111000000" ++ List.replicate 66 true by rfl]
  rw [show bits "0000111000000111111111111111111111111111111111111" = bits "0000111000000" ++ List.replicate 36 true by rfl]
  rw [show bits "1111111111111111111111111111111111111111111111110000011111111111111111100111111" = List.replicate 48 true ++ bits "0000011111111111111111100111111" by rfl]
  rw [show bits "1111111111111111111111111111111111110000011111111111111111100111111" = List.replicate 36 true ++ bits "0000011111111111111111100111111" by rfl]
  simp only [List.append_assoc]
  rw [joins 66 (42*k) 48,joins 36 (42*(k+1)) 36]
  rw [show 66+42*k+48=36+42*(k+1)+36 by omega]
'''

def emit(rows):
    s=HEADER
    for ident,table,entry,steps,cost3 in SPECS:
        assert rows[ident]==table
        tr=table.replace('_','');tab=[tr[j:j+3] for j in range(0,36,3)]
        c=(4,[],list(BASE+'1'*36)+[X(ONES)]+list('1'*36+TAIL))
        s+=f'\nnamespace M{ident}\ndef table : PartialMachine := fun s => match s.1.val,s.2 with\n'
        for j,v in enumerate(tab):
            if v!='---':s+=f'  | {j//2},{str(bool(j%2)).lower()} => some (some ⟨{str(v[0]=="1").lower()},{str(v[1]=="R").lower()},{ord(v[2])-65}⟩)\n'
        s+='  | _,_ => none\n'
        s+=f'def family (k : Nat) : Z0 := {conf(c)}\ntheorem entry : run0 table {entry} ⟨0,[],[]⟩ = some (family 0) := by decide\n'
        costs=[];fixed=variable=0
        for i,n in enumerate(steps):
            j=2*i;d=c
            for _ in range(n):d=raw(tab,d)
            s+=f'theorem s{j} (k : Nat) : run0 table {n} {conf(c)} = some {conf(d)} := by rfl\n'
            fixed+=n;costs.append(str(n));c=d
            if i==len(MACROS):break
            side,q,sp,dp,I,O,dt=MACROS[i];dt=cost3 if dt is None else dt;j+=1
            assert c[0]==q
            lp,rp=(sp,dp) if side==0 else (dp,sp)
            l,r=c[1:];assert l[:len(lp)]==list(lp) and r[:len(rp)]==list(rp)
            L=l[len(lp)+(1 if side==0 else 0):];R=r[len(rp)+(1 if side==1 else 0):]
            assert (l[len(lp)] if side==0 else r[len(rp)])==X(I)
            d=(q,list(lp)+([X(O)] if side==1 else [])+L,list(rp)+([X(O)] if side==0 else [])+R)
            inpL=f'{bits(lp)} ++ {bits(I)} ++ L' if side==0 else f'{bits(lp)} ++ L'
            inpR=f'{bits(rp)} ++ {bits(I)} ++ R' if side==1 else f'{bits(rp)} ++ R'
            outL=f'{bits(lp)} ++ {bits(O)} ++ L' if side==1 else f'{bits(lp)} ++ L'
            outR=f'{bits(rp)} ++ {bits(O)} ++ R' if side==0 else f'{bits(rp)} ++ R'
            s+=f'theorem one{j} (L R : List Bool) : run0 table {dt} ⟨{q}, {inpL}, {inpR}⟩ = some ⟨{q}, {outL}, {outR}⟩ := by rfl\n'
            s+=f'theorem s{j} (k : Nat) : run0 table ({dt}*k) {conf(c)} = some {conf(d)} := by\n  exact sweep{"L" if side==0 else "R"} table {q} ({bits(lp)}) ({bits(rp)}) ({bits(I)}) ({bits(O)}) {dt} one{j} k ({tape(L)}) ({tape(R)})\n'
            c=d;variable+=dt;costs.append(f'{dt}*k')
        assert c==(4,[],list(BASE+'1'*66)+[X(ONES)]+list('1'*48+TAIL))
        assert (fixed,variable)==((3524,812) if ident==828 else (3174,784))
        cost=f'{fixed}+{variable}*k'
        s+=f'theorem growthRaw (k : Nat) : run0 table ({cost}) (family k) = some {conf(c)} := by\n'
        s+='  have h := '+'join0 ('*16+'s0 k'+''.join(f') (s{j} k)' for j in range(1,17))+'\n'
        s+=f'  rw [show {"+".join(costs)}={cost} by omega] at h\n  exact h\n#print axioms growthRaw\n'
        s+=f'''theorem growth (k : Nat) : run0 table ({cost}) (family k) = some (family (k+1)) := by
  have h := growthRaw k
  rw [familyEq k] at h
  exact h

theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=
  never_of_growth table family {entry} (fun k => {cost}) entry (by intro k; omega) growth m hm

#print axioms never
end M{ident}
'''
    return s+'end BB6.Agent4Raw56.LE0LAGrowth\n'

if __name__=='__main__':
    data=Path(sys.argv[1]).read_bytes()
    assert hashlib.sha256(data).hexdigest()=='aba63f28439c707c3343fd4ff53f66717d5924b88b1aa8012947f6039e0da7ef'
    Path(sys.argv[2]).write_text(emit(data.decode().splitlines()))
