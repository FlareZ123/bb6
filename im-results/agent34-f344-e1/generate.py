"""Generate Raw0 E1 source-checkable cuts. Discovery is untrusted."""
from collections import Counter
from pathlib import Path
import json,sys
MOVES=[w+d+q for q in 'ABCDEF' for w in '01' for d in 'LR']
ORDER=[w+d+q for w in '01' for d in 'LR' for q in 'ABCDEF']
BASE='1RB0RC_0LA---_1LD---_1LE---_1RF---_1RA0RF'.replace('_','')
CLOSED={'0LA','0RE','0RF','1LB','1LC','1LD','1LE','1RE','1RF'}
def scan(tab,limit=1000,period=512):
 O=limit+10;q=0;h=O;bits=0;history=[]
 for t in range(limit+1):
  lo=hi=h
  for e in range(t-1,max(-1,t-period-1),-1):
   qe,he,be=history[e];lo=min(lo,he);hi=max(hi,he)
   if qe!=q:continue
   delta=h-he
   if delta>=0 and (be>>lo)==(bits>>(lo+delta)):return ['side',e,t-e,True,lo-O]
   if delta<=0 and (be&((1<<(hi+1))-1))==((bits&((1<<(hi+delta+1))-1))<<(-delta)):return ['side',e,t-e,False,hi-O]
  history.append((q,h,bits));s=2*q+((bits>>h)&1);m=tab[s]
  if m=='---':return ['hole',t,s]
  if m[0]=='1':bits|=1<<h
  else:bits&=~(1<<h)
  q=ord(m[2])-65;h+=1 if m[1]=='R' else -1
 return ['unknown']
counts=Counter();unknown=[]
def visit(tab):
 w=scan(tab);k=w[0]
 if k=='hole':
  if tab.count('---')==1: w[0]='last'
  else:
   w[0]='split';t,s=w[1:];children=[]
   for mv in MOVES:
    p=tab.copy();p[s]=mv;children.append(visit(p))
   w.append(children)
 counts[w[0]]+=1
 if k=='unknown':unknown.append(''.join(tab))
 return w
def slot(s):return f'({s//2},{str(bool(s%2)).lower()})'
def act(m):return f'⟨{str(m[0]=="1").lower()},{str(m[1]=="R").lower()},{ord(m[2])-65}⟩'
def tree(t):
 k=t[0]
 if k=='side':return f'.closed (.cycle {t[1]} {t[2]} {str(t[3]).lower()} ({t[4]}))'
 if k=='last':return f'.closed (.last {t[1]} {slot(t[2])})'
 if k=='unknown':return '.unresolved'
 return f'.split {t[1]} {slot(t[2])} (byCutMove [\n'+',\n'.join(tree(t[3][MOVES.index(m)]) for m in ORDER)+'])'
def emit(roots,out):
 head='''import Raw133Base
import Raw131Adapter
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent34F344E1
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut
open BB6.Agent1Raw133 BB6.Agent50TNFPilot
'''
 lines=['def e1Table (mv : Move) : PartialMachine := fun s =>','  match s.1.val,s.2 with']
 for j in range(12):
  m=BASE[j*3:j*3+3]
  if j==9: lines.append(f'  | {j//2},{str(bool(j%2)).lower()} => some (some mv)')
  elif m!='---':lines.append(f'  | {j//2},{str(bool(j%2)).lower()} => some (some {act(m)})')
 lines+=['  | _,_ => none','theorem e1root (mv : Move) : e1Table mv initialSlot = some (some ⟨true,true,1⟩) := rfl','theorem e1nohalt (mv : Move) : weightedTNFNoAssignedHalt (e1Table mv) := by','  intro s','  unfold e1Table','  split <;> simp','end BB6.Agent34F344E1']
 (out/'E1Base.lean').write_text(head+'\n'.join(lines)+'\n')
 for m,t in roots.items():
  name='E1'+m[2]+m[1]+m[0]; mv=act(m)
  lines=[f'def cut : Cut := {tree(t)}',f'theorem checked : check 7014 (e1Table {mv}) 6 cut = true := by decide',f'def frontier := residuals (e1Table {mv}) 6 cut',f'theorem bounded (h : ∀ e ∈ frontier, ∀ m, compatible e.2 m → WeightedBound 7014 m) :',f'    ∀ m, compatible (e1Table {mv}) m → WeightedBound 7014 m := by','  intro m hm','  exact bound_of_residuals 7014 7014 _ 6 cut (by decide) (by decide) (support6 _) (e1root _) (e1nohalt _) checked h m (compatible_quotient_of_compatible _ _ hm)','#print axioms bounded']
  if 'unknown' not in str(t):lines += ['theorem no_residuals : frontier = [] := by decide',f'theorem closed : ∀ m, compatible (e1Table {mv}) m → WeightedBound 7014 m := by','  apply bounded','  simp [no_residuals]','#print axioms closed']
  (out/(name+'.lean')).write_text('import E1Base\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace BB6.Agent34F344E1.'+name+'\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent46CanonicalCut BB6.Agent1Raw133 BB6.Agent50TNFPilot\n'+'\n'.join(lines)+'\nend BB6.Agent34F344E1.'+name+'\n')
if __name__=='__main__':
 out=Path(sys.argv[1] if len(sys.argv)>1 else 'generated');out.mkdir(parents=True,exist_ok=True)
 roots={}
 for m in MOVES:
  if m in CLOSED or m=='0LB':continue
  tab=[BASE[i:i+3] for i in range(0,36,3)];tab[9]=m;roots[m]=visit(tab)
  print(m,counts,len(unknown),flush=True)
 assert counts=={'side':2727,'last':893,'split':160,'unknown':74}
 (out/'e1.json').write_text(json.dumps({'roots':roots,'unknown':unknown,'counts':dict(counts)}))
 (out/'unknown.tsv').write_text(''.join(f'{i} {t}\n' for i,t in enumerate(unknown)))
 emit(roots,out)
