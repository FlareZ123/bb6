#!/usr/bin/env python3
"""Emit bounded-memory original-kernel n-gram certificate proofs.

Input JSON is [ordinal, literal, k, edges, ids] in the canonical_search
ngram format (window k). Output files form an acyclic dependency graph.
Every subtree check is proved by decide +kernel; joins use arithmetic
normalization, with no trusted native code or additional axioms.
"""
import json,sys
from pathlib import Path

def codes(t): return [24 if x == '---' else 4*(ord(x[2])-65)+2*int(x[0])+int(x[1]=='R') for x in [t.replace('_','')[j:j+3] for j in range(0,36,3)]]
def mask(xs): return hex(sum(x<<(2*i) for i,x in enumerate(xs)))
def trie(xs):
 if not xs:return '.empty'
 if len(xs)==1 and xs[0]==0:return '.leaf'
 return f'(.branch {trie([x//2 for x in xs if x%2==0])} {trie([x//2 for x in xs if x%2==1])})'

def generate(i,limit=128):
 _,t,k,edges,ids=json.loads(Path(f'deep-{i}.json').read_text());K=2**k;rows=[[] for _ in range(12)]
 for a in ids:rows[a//(K*K)].append(a%(K*K))
 ns=f'BB6.Agent35.Raw44B10LB.Split.Leaf{i}';pre=f'Split{i}';base=f'import NGramCertificate\nimport FARCheck\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace {ns}\nopen BB6Coverage BB6.Agent1NGram\n'; defs=[];tasks=[];joins=[]
 def go(xs,j,d=0,r=0):
  name=f't{j}_{d}_{r}';proof=f'h{j}_{d}_{r}';fn=f'(fun x => stateStepOK table cert {j//2} {str(bool(j%2)).lower()} (({2**d}*x+{r})/{K}) (({2**d}*x+{r})%{K}))'
  if len(xs)<=limit:
   defs.append(f'def {name} : Trie := {trie(xs)}');tasks.append((proof,f'theorem {proof} : {name}.all {fn} = true := by decide +kernel'))
  else:
   a,ha=go([x//2 for x in xs if x%2==0],j,d+1,r);b,hb=go([x//2 for x in xs if x%2==1],j,d+1,r+2**d)
   defs.append(f'def {name} : Trie := .branch {a} {b}')
   joins.append(f'''theorem {proof} : {name}.all {fn} = true := by
  change ({a}.all (fun x => stateStepOK table cert {j//2} {str(bool(j%2)).lower()} (({2**d}*(2*x)+{r})/{K}) (({2**d}*(2*x)+{r})%{K})) && {b}.all (fun x => stateStepOK table cert {j//2} {str(bool(j%2)).lower()} (({2**d}*(2*x+1)+{r})/{K}) (({2**d}*(2*x+1)+{r})%{K}))) = true
  simp only [show ∀ x : Nat, {2**d}*(2*x)+{r} = {2**(d+1)}*x+{r} by intro; omega, show ∀ x : Nat, {2**d}*(2*x+1)+{r} = {2**(d+1)}*x+{r+2**d} by intro; omega, {ha}, {hb}, Bool.and_self]''')
  return name,proof
 roots=[go(xs,j) for j,xs in enumerate(rows)]
 Path(pre+'Data.lean').write_text(base+f'def table : PartialMachine := FAR.fromCodes {codes(t)}\n'+'\n'.join(defs)+f'\ndef cert : Cert := ⟨{k-1}, {mask(edges[0])}, {mask(edges[1])}, #[{",".join(a for a,b in roots)}]⟩\nend {ns}\n')
 imports=[]
 for pos in range(0,len(tasks),12):
  mod=pre+'Proof'+str(pos//12); imports.append(mod);Path(mod+'.lean').write_text(f'import {pre}Data\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace {ns}\nopen BB6Coverage BB6.Agent1NGram\n'+'\n'.join(t[1] for t in tasks[pos:pos+12])+f'\nend {ns}\n')
 proof='\n'.join(joins)+'\n'
 for j,(name,h) in enumerate(roots):proof+=f'''theorem row{j} : (row cert {j//2} {str(bool(j%2)).lower()}).all (fun i => stateStepOK table cert {j//2} {str(bool(j%2)).lower()} (i / 2^(cert.n+1)) (i % 2^(cert.n+1))) = true := by
  change {name}.all (fun i => stateStepOK table cert {j//2} {str(bool(j%2)).lower()} (i / {K}) (i % {K})) = true
  simpa only [Nat.one_mul, Nat.add_zero] using {h}
'''
 proof+=f'''theorem checked : check table cert = true := by
  unfold check
  have a : edgeOK cert.left 0 false = true := by decide +kernel
  have b : edgeOK cert.right 0 false = true := by decide +kernel
  have c : stateOK cert 0 false 0 0 = true := by decide +kernel
  simp only [a,b,c,Bool.true_and]
  rw [List.all_eq_true]
  intro q _
  rw [List.all_eq_true]
  intro a _
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases a
'''+''.join(f'  · exact row{j}\n' for j in range(12))+'''theorem never (m : Machine) (hm : compatible table m) : NeverHalts m := BB6.Agent1NGram.never table cert checked m hm
#print axioms never
'''
 Path(pre+'.lean').write_text(''.join(f'import {mod}\n' for mod in imports)+'set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'+f'namespace {ns}\nopen BB6Coverage BB6.Agent1NGram\n'+proof+f'end {ns}\n');print(i,len(tasks),len(imports))
if __name__=='__main__':generate(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 128)
