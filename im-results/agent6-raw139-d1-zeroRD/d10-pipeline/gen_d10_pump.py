"""Generate the two exact, arbitrary-parameter Raw139 D10 pumping proofs.
Run: python3 gen_d10_pump.py OUTPUT_DIRECTORY
The output is untrusted until the generated Lean modules compile.
"""
import sys
from pathlib import Path

def bits(b):return '['+','.join('true' if x else 'false' for x in b)+']'
def conf(z):q,l,r=z;return f'⟨{q},{bits(l)},{bits(r)}⟩'
def cut(z,side,j):
 q,l,r=z;l=list(l);r=list(r);v=[l,r][side];tail=v[j:];del v[j:];return [q,l,r],tail

def step(p,z):
 q,l,r=z;a=l[0] if l else 0;v=p[2*q+a];assert v!=24
 w=v//2%2
 return [v//4,[(r[0] if r else 0),w]+l[1:],r[1:]] if v%2 else [v//4,l[1:],[w]+r]

dest=Path(sys.argv[1]) if len(sys.argv)>1 else Path('.')
dest.mkdir(parents=True,exist_ok=True)
for code in [7,8]:
 w='false' if code==7 else 'true';entry=4681 if code==7 else 4891
 p=[7,19,11,code,14,3,10,13,23,16,1,24]
 initial_j,t1,t2,total,c1,lp=(30,738,2072,2094,320,[0]+[1]*8+[0]) if code==7 else (29,765,2152,2174,328,[0]+[1]*7+[0])
 traj=[[4,[],[0]*68+[1]*11]];actions=[];side=1;j=initial_j;I=[0]*16
 for t in range(total):
  q,l,r=traj[-1]
  if t==t1:
   assert side==1 and j==0 and l[:len(lp)]==lp
   actions.append(['sweep',t,side,j,I,0,len(lp),[1]*16,c1,lp,[]]);side=0;j=len(lp);I=[1]*16
  if t==t2:
   assert side==0 and j==0
   actions.append(['sweep',t,side,j,I,1,0,[0]*16,16,[],[]]);side=1;j=0;I=[0]*16
  right=p[2*q+(l[0] if l else 0)]%2
  assert not (side==0 and j==0 or side==1 and right and j==0)
  actions.append(['raw',t,side,j,I]);j+=(1 if right else -1) if side==0 else (-1 if right else 1)
  traj.append(step(p,traj[-1]))
 assert traj[-1]==[4,[],[0]*84+[1]*11] and side==1 and j==22
 out=['import D1TenPump','set_option maxHeartbeats 0','set_option maxRecDepth 100000',f'namespace BB6.Agent6D1TenPump.P{code}','open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay','open BB6.Agent6D1TenPump',f'abbrev M := p {w}','def block0 : List Bool := '+bits([0]*16),'def block1 : List Bool := '+bits([1]*16),'def family (n : Nat) : Z0 := ⟨4,[],List.replicate (68+16*n) false ++ List.replicate 11 true⟩','theorem rep0 (n : Nat) : rep block0 n = List.replicate (16*n) false := by','  induction n with','  | zero => rfl','  | succ n ih =>','    change block0 ++ rep block0 n = _','    rw [ih]','    change List.replicate 16 false ++ List.replicate (16*n) false = _','    rw [List.replicate_append_replicate]','    congr 1','    omega']
 def cf(t,side,j,I):
  z,S=cut(traj[t],side,j);b='block0' if I[0]==0 else 'block1';return f'appendTail {str(side==0).lower()} {conf(z)} (rep {b} n ++ {bits(S)})'
 pos=0;g=0;proofs=[];costs=[];end=None
 while pos<len(actions):
  a=actions[pos]
  if a[0]=='raw':
   _,t,side,j,I=a;endpos=pos
   while endpos<len(actions) and actions[endpos][0]=='raw' and endpos-pos<128:endpos+=1
   _,t2,side2,j2,I2=actions[endpos-1];q,l,r=traj[t2];right=p[2*q+(l[0] if l else 0)]%2;j2+= (1 if right else -1) if side==0 else (-1 if right else 1);t2+=1
   z,S=cut(traj[t],side,j);u,T=cut(traj[t2],side,j2);assert S==T
   name=f'r{g}';B='block0' if I[0]==0 else 'block1';bs=str(side==0).lower();k=t2-t
   out += [f'theorem {name} (n : Nat) : run0 M {k} ({cf(t,side,j,I)}) = some ({cf(t2,side,j2,I)}) := by',f'  exact guardedRun_sound M {bs} {k} {conf(z)} {conf(u)} (rep {B} n ++ {bits(S)}) (by decide +kernel)']
   pos=endpos;end=(t2,side,j2,I);costs.append(str(k))
  else:
   _,t,side,j,I,d,k,O,c,lp,rp=a;q,l,r=traj[t];L=l[len(lp):];R=r[len(rp):];name=f'r{g}';sweep='sweepR' if side==1 else 'sweepL';IB='block0' if I[0]==0 else 'block1';OB='block0' if O[0]==0 else 'block1';rawL=f'{bits(lp)} ++ {IB} ++ X' if side==0 else f'{bits(lp)} ++ X';rawR=f'{bits(rp)} ++ {IB} ++ Y' if side==1 else f'{bits(rp)} ++ Y';outL=f'{bits(lp)} ++ {OB} ++ X' if d==0 else f'{bits(lp)} ++ X';outR=f'{bits(rp)} ++ {OB} ++ Y' if d==1 else f'{bits(rp)} ++ Y'
   out += [f'theorem {name} (n : Nat) : run0 M ({c}*n) ({cf(t,side,j,I)}) = some ({cf(t,d,k,O)}) := by', f'  have one : ∀ X Y : List Bool, run0 M {c} ⟨{q},{rawL},{rawR}⟩ = some ⟨{q},{outL},{outR}⟩ := by','    intro X Y','    rfl',f'  simpa only [appendTail, List.append_assoc, List.cons_append, List.nil_append, Bool.false_eq_true, ite_false, ite_true] using {sweep} M {q} {bits(lp)} {bits(rp)} {IB} {OB} {c} one n {bits(L)} {bits(R)}']
   pos+=1;end=(t,d,k,O);costs.append(f'{c}*n')
  proofs.append(name);g+=1
 ini=(0,1,initial_j,[0]*16);fin=end
 for label,pt,zeros,num in [('start_eq',ini,68,'n'),('end_eq',fin,84,'n+1')]:
  t,side,j,I=pt;assert side==1 and I==[0]*16
  out += [f'theorem {label} (n : Nat) : {cf(*pt)} = family ({num}) := by',f'  change (⟨4,[],List.replicate {j} false ++ (rep block0 n ++ (List.replicate {zeros-j} false ++ List.replicate 11 true))⟩ : Z0) = family ({num})','  rw [rep0]','  unfold family','  simp only [← List.append_assoc, List.replicate_append_replicate]',f'  rw [show {j}+(16*n+{zeros-j}) = 68+16*({num}) by omega]']
 expr=f'{proofs[0]} n'
 for name in proofs[1:]:expr=f'join0 ({expr}) ({name} n)'
 cost=2094 if code==7 else 2174;coef=336 if code==7 else 344
 out += [f'theorem growth (n : Nat) : run0 M ({cost}+{coef}*n) (family n) = some (family (n+1)) := by',f'  have h := {expr}',f'  rw [start_eq,end_eq] at h',f'  rw [show {"+".join(costs)} = {cost}+{coef}*n by omega] at h', '  exact h']
 z=[0,[],[]];eproof=[]
 for t in range(0,entry,128):
  k=min(128,entry-t);u=z
  for _ in range(k):u=step(p,u)
  name=f'e{t}';out += [f'theorem {name} : run0 M {k} {conf(z)} = some {conf(u)} := by decide +kernel'];eproof.append(name);z=u
 assert z==traj[0]
 expr=eproof[0]
 for name in eproof[1:]:expr=f'join0 ({expr}) {name}'
 out += [f'theorem entry : run0 M {entry} ⟨0,[],[]⟩ = some (family 0) := by',f'  exact {expr}',f'theorem never (m : Machine) (hm : compatible M m) : NeverHalts m := never_of_growth M family {entry} (fun n => {cost}+{coef}*n) entry (by intro n; omega) growth m hm',f'theorem cover (B : Nat) : Cover (WeightedBound B) M := .leaf M (fun m hm => weighted_never B m (never m hm))','#print axioms cover',f'end BB6.Agent6D1TenPump.P{code}']
 (dest/f'D1TenPump{code}.lean').write_text('\n'.join(out)+'\n')
