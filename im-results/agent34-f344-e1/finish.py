#!/usr/bin/env python3
"""Finish the E1 cuts by independent Lean certificates, and assemble a conditional parent.
Run after generate.py; pass its output dir and a directory containing the pinned tools.
"""
import sys,json,pathlib
from collections import defaultdict
out=pathlib.Path(sys.argv[1]); tools=pathlib.Path(sys.argv[2]);sys.path.insert(0,str(tools))
from emit_packed132 import cert_ng,cert_run
D=json.loads((out/'e1.json').read_text()); BASE='1RB0RC0LA---1LD---1LE---1RF---1RA0RF'
MOVES=[w+d+q for q in 'ABCDEF' for w in '01' for d in 'LR']
ORDER=[w+d+q for w in '01' for d in 'LR' for q in 'ABCDEF']
ids={t:i for i,t in enumerate(D['unknown'])};assert len(ids)==74
ng={int(i):row for line in (out/'ngram.tsv').read_text().splitlines() for i,*row in [line.split()]}
run={int(i):row for line in (out/'run.tsv').read_text().splitlines() for i,*row in [line.split()]}
assert len(ng)==61 and len(run)==12 and set(ng).isdisjoint(run) and set(ng)|set(run)==set(range(74))-{27}
header='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
ns='BB6.Agent34F344E1'
opens='open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent1Raw133 BB6.Agent50TNFPilot\n'
def write(name,imports,body,namespace):
 (out/(name+'.lean')).write_text(''.join(f'import {m}\n' for m in imports)+header+f'namespace {namespace}\n'+opens+body+f'\nend {namespace}\n')
for i,t in enumerate(D['unknown']):
 if i==27:continue
 cert=(cert_ng if i in ng else cert_run)(i,t,ng.get(i,run.get(i)))
 write(f'E1Hard{i:02}', ['E1Base','NGramCertificate','FastBiDFA','FARCheck'],cert+f'\n#print axioms M{i}.safe\n',ns)
def slot(s):return f'({s//2},{str(bool(s%2)).lower()})'
def act(m):return f'⟨{str(m[0]=="1").lower()},{str(m[1]=="R").lower()},{ord(m[2])-65}⟩'
def tree(t,table,imports):
 k=t[0]
 if k=='side':return f'.closed (.cycle {t[1]} {t[2]} {str(t[3]).lower()} ({t[4]}))'
 if k=='last':return f'.closed (.last {t[1]} {slot(t[2])})'
 if k=='unknown':
  i=ids[table]
  if i==27:
   assert table[21:24]=='---' and table.count('---')==1
   return '.closed (.last 1241 (3,true))'
  imports.add(f'E1Hard{i:02}');return f'.bounded M{i}.table 0 M{i}.safe'
 s=t[2]*3;assert table[s:s+3]=='---'
 return f'.split {t[1]} {slot(t[2])} (byCutMove [\n'+',\n'.join(tree(t[3][MOVES.index(m)],table[:s]+m+table[s+3:],imports) for m in ORDER)+'])'
roots={}
for m,t in D['roots'].items():
 name='E1'+m[2]+m[1]+m[0];mv=act(m)
 if 'unknown' not in str(t):roots[m]=name;continue
 name='Full'+name;roots[m]=name;imports={'E1Base'}
 cut=tree(t,BASE[:27]+m+BASE[30:],imports)
 lines=[f'def cut : Cut := {cut}',f'theorem checked : check 7014 (e1Table {mv}) 6 cut = true := by decide',f'def frontier := residuals (e1Table {mv}) 6 cut',f'theorem no_residuals : frontier = [] := by decide',f'theorem closed : ∀ m, compatible (e1Table {mv}) m → WeightedBound 7014 m := by',f'  intro m hm',f'  apply bound_of_residuals 7014 7014 _ 6 cut (by decide) (by decide) (support6 _) (e1root _) (e1nohalt _) checked _ m (compatible_quotient_of_compatible _ _ hm)',f'  simp [← show frontier = residuals (e1Table {mv}) 6 cut from rfl, no_residuals]','#print axioms closed']
 write(name,sorted(imports),'\n'.join(lines),ns+'.'+name)
side={'0LA':(6,17,0),'0RE':(8,10,2),'0RF':(6,9,0),'1LB':(32,19,0),'1LC':(24,15,0),'1LD':(6,13,0),'1LE':(6,11,0),'1RE':(8,10,2),'1RF':(6,9,0)}
terms=[]
for m in ORDER:
 if m in side:
  e,p,b=side[m];terms.append(f'.closed (.cycle {e} {p} true ({b}))')
 elif m=='0LB':terms.append(f'.bounded (e1Table {act(m)}) 7014 h')
 else:terms.append(f'.bounded (e1Table {act(m)}) 7014 {roots[m]}.closed')
body='''def p6 : PartialMachine := FAR.fromCodes [7,9,0,24,14,24,18,24,23,24,3,21]
theorem p6root : p6 initialSlot = some (some ⟨true,true,1⟩) := by decide
theorem p6nohalt : weightedTNFNoAssignedHalt p6 := by
  intro s
  rcases s with ⟨q,a⟩
  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> decide
abbrev P7Bound := ∀ m, compatible (e1Table ⟨false,false,1⟩) m → WeightedBound 7014 m
def cut (h : P7Bound) : Cut := .split 14 (4,true) (byCutMove [
'''+',\n'.join(terms)+'''])
theorem checked (h : P7Bound) : check 7014 p6 6 (cut h) = true := rfl
theorem no_residuals (h : P7Bound) : residuals p6 6 (cut h) = [] := rfl
theorem p6_bound (h : P7Bound) : ∀ m, compatible p6 m → WeightedBound 7014 m := by
  intro m hm
  apply bound_of_residuals 7014 7014 _ 6 (cut h) (by decide) (by decide) (support6 _) p6root p6nohalt (checked h) _ m (compatible_quotient_of_compatible _ _ hm)
  simp [no_residuals h]
#print axioms p6_bound
'''
# machine encoding 4*q + 2*w + d; construct rather than trust typed list.
from emit_packed132 import codes
body=body.replace('[7,9,0,24,14,24,18,24,23,24,3,21]',str(codes(BASE)))
write('E1Join',['E1Base','FARCheck']+sorted(roots.values()),body,ns+'.Join')
print('generated',len(ng)+len(run),'hard certificates;',len(roots),'roots; E1Join')
