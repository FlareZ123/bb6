"""Emit untrusted Lean certificate data and kernel checks for 23919."""
import json,sys
from pathlib import Path
from collections import defaultdict
from contextlib import redirect_stdout

def ll(xs):return '['+','.join(map(str,xs))+']'
def pl(xs):return '['+','.join(f'({x},{y})' for x,y in xs)+']'
def bl(x):return str(x).lower()
def balanced(names,lo,hi):
 if hi-lo==1:return names[lo]
 mid=(lo+hi)//2
 return f'(if i < {mid} then {balanced(names,lo,mid)} else {balanced(names,mid,hi)})'
NS='BB6.Agent4Raw56.LE23919'
BASE='Raw56LE23919'
pre=f'''set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NS}
open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent4RunStack
'''
def emit(c):
 print('import '+BASE+'Core\n'+pre)
 print('def p : PartialMachine := fun (q,b) =>\n  match q.val,b with')
 raw='1RB0LB_1RC---_0RD1RE_1LD1LE_1RF0LE_0RA0RA'.replace('_','')
 for k in range(12):
  s=raw[3*k:3*k+3];v='none' if s=='---' else f'some (some ⟨{bl(s[0]=="1")},{bl(s[1]=="R")},{ord(s[2])-65}⟩)'
  print(f'  | {k//2},{bl(k%2==1)} => {v}')
 print('  | _,_ => none')
 for d,E in enumerate(c['edges']):
  n=1+max(max(t,s) for t,x,s in E);rev=[[] for _ in range(n)];fwd=[[] for _ in range(n)]
  for t,x,s in E:rev[t].append((x,s));fwd[s].append((x,t))
  for k,tab in enumerate((rev,fwd)):
   print(f'def st{d}_{k} (i : Nat) : List (Nat × Nat) := if i < {n} then '+balanced([pl(row) for row in tab],0,n)+' else []')
  print(f'def st{d} : Stack := ⟨st{d}_0,st{d}_1⟩')
 rows=defaultdict(list)
 for (i,j,g),(lp,rp,lo,ro,gi,go,k) in zip(c['sections'],c['rules']):
  assert g==gi
  rows[i].append(f'({j},⟨{ll(lp)},{ll(rp)},{ll(lo)},{ll(ro)},{bl(gi)},{bl(go)},{k}⟩)')
 n=1+max(rows)
 for i in range(n): print(f'def row{i} : List (Nat × PhaseRule) := ['+',\n'.join(rows[i])+']')
 print('def rows (i : Nat) : List (Nat × PhaseRule) := '+balanced([f'row{i}' for i in range(n)],0,n))
 print(f'def cert : PhaseCert := ⟨st0,st1,{n},rows⟩')
 print('end '+NS)
 return n

def modules(c,out):
 out.mkdir(parents=True,exist_ok=True)
 with (out/(BASE+'Data.lean')).open('w') as f,redirect_stdout(f):n=emit(c)
 for i in range(n):
  (out/f'{BASE}Check{i}.lean').write_text(f'import {BASE}Data\n'+pre+f'theorem row_ok_{i} : cert.checkRow p {i} = true := by rfl\nend {NS}\n')
 final=''.join(f'import {BASE}Check{i}\n' for i in range(n))+pre+f'''theorem checked : cert.check p = true := by
  change ({ll(range(n))} : List Nat).all (cert.checkRow p) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,{','.join(f'row_ok_{i}' for i in range(n))}]
def entryZ : Z0 := (run0 p 7 ⟨0,[],[]⟩).getD ⟨0,[],[]⟩
theorem entry : run0 p 7 ⟨0,[],[]⟩ = some entryZ := by rfl
theorem entry_eq : ZEq entryZ (secW false [] [259]) := ⟨rfl,trim_eq (by rfl),trim_eq (by rfl)⟩
theorem entryInv : cert.Inv entryZ := PhaseCert.entryInv entry_eq (by rfl)
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m := PhaseCert.never checked entry entryInv m hm
theorem cover_never : Cover NeverHalts p := Cover.leaf p never
#print axioms checked
#print axioms never
#print axioms cover_never
end {NS}
'''
 (out/(BASE+'.lean')).write_text(final)
 print(n)
if __name__=='__main__':modules(json.loads(Path(sys.argv[1]).read_text()),Path(sys.argv[2]))
