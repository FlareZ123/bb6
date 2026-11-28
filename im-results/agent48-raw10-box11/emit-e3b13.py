import json,collections,sys,pathlib
sys.path.insert(0,'deps/home/runner/work/bb6/bb6/im-results/agent49-raw10-box6/generated')
from emit_box6 import emit_ngram
from scan import discover
base=(8,25,11,13,17,13,11,25,3,25,25,25)
rows=json.load(open('sweeps-good.json'));bank=[t for t,s in rows if t[3]==13]
leaves={tuple(t):w for t,w in json.load(open('e3b13.json'))}
solved={tuple(t):w for t,w in json.load(open('e3b13-solved.json'))}
res={tuple(t) for t in json.load(open('e3b13-res.json'))}
B=1000
class Node:
 def __init__(self,t,sub):
  self.t=t;self.kids=[];self.w=None;self.id=None
  if len(sub)==1 and sub[0]==t:
   w=leaves[t]
   if w[0]=='open':
    if t in solved:w=solved[t]
    elif t in res or any(all(a==v or v==25 for a,v in zip(t,u)) for u in bank):w=['external']
    else:raise ValueError(t)
   self.w=w;self.n=1;return
  for s,v in enumerate(t):
   if v==25 and all(x[s]!=25 for x in sub) and len({x[s] for x in sub})==25:
    self.s=s;break
  else:raise ValueError((t,len(sub)))
  gr=collections.defaultdict(list)
  for x in sub:gr[x[s]].append(x)
  self.kids=[Node(t[:s]+(v,)+t[s+1:],gr[v]) for v in range(25)]
  self.n=sum(x.n for x in self.kids)
 def expr(self):
  if self.w is not None:
   w=self.w
   if w[0] in ('halt','last'):return f'(.leaf (.{w[0]} {w[1]}))'
   if w[0]=='ray':return f'(.leaf (.ray {str(w[1]).lower()} {w[2]} {w[3]} {w[4]}))'
   if w[0]=='ngram':return f'(.leaf (.ngram {emit_ngram(w[1])}))'
   if w[0]=='external':return '(.leaf .external)'
   raise ValueError(w)
  return f'(.split ({self.s//2},{str(bool(self.s%2)).lower()}) #[\n'+',\n'.join(x.expr() for x in self.kids)+'\n])'
root=Node(base,list(leaves));assert root.n==8425
parts=[];joins=[]
def visit(n):
 if n.n<=150:
  n.id=len(parts);parts.append(n)
 else:
  for x in n.kids:visit(x)
  n.id=len(parts)+10000+len(joins);joins.append(n)
visit(root)
header='''import E3B13External
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent48E3B13
open BB6Coverage BB6.Agent49BoxBridge BB6.Agent48Box12 BB6.Agent48PackedFinite
open BB6.Agent49Box (Fits)
open BB6.Agent49Box6 (fromCodes decode partialEq_sound)
'''
def codes(t):return '#['+','.join(map(str,t))+']'
def sig(n):return f'theorem node{n.id} (m : Machine) (hm : Fits BB6.Agent48Box11.baseBox m) (hp : compatible (fromCodes {codes(n.t)}) m) : DecidedBelow {B} m :='
files=[]
current=[];mass=0
for n in parts:
 if current and mass+n.n>300:
  files.append(current);current=[];mass=0
 current.append(n);mass+=n.n
if current:files.append(current)
for i,part in enumerate(files):
 s=header
 for n in part:
  s+=f'def tree{n.id} : Tree := {n.expr()}\n'
  s+=f'theorem check{n.id} : fastTree {B} ext BB6.Agent48Box11.baseBox 7 {codes(n.t)} tree{n.id} = true := by decide +kernel\n'
  s+=sig(n)+f'\n  fastTree_sound {B} ext (ext_sound {B}) BB6.Agent48Box11.baseBox 7 _ _ (by rfl) check{n.id} m hm hp\n'
 pathlib.Path(f'E3B13Shard{i}.lean').write_text(s+'end BB6.Agent48E3B13\n')
s=''.join(f'import E3B13Shard{i}\n' for i in range(len(files)))+header
for n in joins:
 slot=f'({n.s//2},{str(bool(n.s%2)).lower()})'
 s+=sig(n)+f' by\n  apply splitAll {B} (fromCodes {codes(n.t)}) {slot} ?_ m hm hp\n  intro v hv m hm hp\n  simp only [List.mem_range] at hv\n  have hvals : '+ ' ∨ '.join(f'v = {v}' for v in range(25))+' := by omega\n  rcases hvals with '+' | '.join('rfl' for _ in range(25))+'\n'
 for v,x in enumerate(n.kids):
  s+=f'  · apply node{x.id} m hm\n    rw [show refine (fromCodes {codes(n.t)}) {slot} (decode {v}) = fromCodes {codes(x.t)} from partialEq_sound (by decide +kernel)] at hp\n    exact hp\n'
s+=f'''theorem source_weighted (m : Machine) (hm : Fits raw10Remainder[11]! m) (he : m (4,false) = decode 3) (hb : m (1,true) = decode 13) : BB6.Agent13BlankDelay.WeightedBound {B+5} m :=
  ordinary_weighted {B+5} {B} (by decide) m (node{root.id} m (BB6.Agent48Box11.sourceMatch_sound _ BB6.Agent48Box11.sourceIndex11 m hm) (BB6.Agent48Box11E3B2.source_compatible 13 m hm (by decide) he hb))
#print axioms source_weighted
end BB6.Agent48E3B13
'''
pathlib.Path('E3B13Cover.lean').write_text(s)
print('shards',len(files),'small nodes',len(parts),'joins',len(joins), 'root',root.id)
