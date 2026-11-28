"""Compile an untrusted canonical search tree into sharded original-source Lean certificates."""
import argparse,json,re
from pathlib import Path


def slots(t): return re.findall('...',t.replace('_',''))
def from_codes(t):return 'FAR.fromCodes ['+','.join(str(24 if s=='---' else 4*(ord(s[2])-65)+2*int(s[0])+int(s[1]=='R')) for s in slots(t))+']'
def fmt(i):return f'{int(i>=12)}{"R" if i%12>=6 else "L"}{chr(65+i%6)}'
def move(i):return f'⟨{str(i>=12).lower()},{str(i%12>=6).lower()},{i%6}⟩'
def slot(j):return f'({j//2}, {str(bool(j%2)).lower()})'
def tbl(p):return '_'.join(''.join(p[i:i+2]) for i in range(0,12,2))
def trie(xs):
 if not xs:return '.empty'
 if len(xs)==1 and xs[0]==0:return '.leaf'
 return f'(.branch {trie([x//2 for x in xs if x%2==0])} {trie([x//2 for x in xs if x%2==1])})'
def mask(xs):return hex(sum(x<<(2*i) for i,x in enumerate(xs)))

def support_cases(table):
 out=[]
 for j,t in enumerate(slots(table)):
  rhs='none' if t=='---' else f'some (some ⟨{str(t[0]=="1").lower()},{str(t[1]=="R").lower()},{ord(t[2])-65}⟩)'
  out.append(f'  · have ht : parent {slot(j)} = {rhs} := by decide +kernel\n    rw [ht] at h\n    cases h\n')
  if t!='---':out.append('    constructor\n    · decide\n    · intro mv he; cases he; decide\n')
 return ''.join(out)

def emit(data,output,prefix,far_dir=None,pump_file=None,threshold=97):
 output.mkdir(parents=True,exist_ok=True)
 ns='BB6.Agent16'+prefix
 complete = not data['boundary'] and not data['stats'].get('known')
 B=max(475 if data['stats'].get('known') else 0,data['stats']['maxQuery']+6)
 far={}
 if far_dir:
  for path in sorted(far_dir.glob('*.out')):
   if not path.read_text().startswith('HIT'):continue
   a=path.read_text().split();i=int(a[1]);t=a[2];d=int(a[3]);rev=bool(int(a[4]));dfa=a[6:a.index('MASK')];far[t]=(i,d,rev,dfa)
 pump={}
 if pump_file and pump_file.exists():
  for line in pump_file.read_text().splitlines():
   r=json.loads(line)
   if r[2] is not None:pump[tbl(slots(r[1]))]=r[0]
 complete = complete and all(r[0] in far or r[0] in pump for r in data['hard'])
 # The proof table is literal and independent of the searcher's simulator.
 header=f'import PackedFastCheck\nimport Agent46CompleteCut\nimport WeightedTNF\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace {ns}\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent31ThreeHole BB6.Agent10ZipAudit\nopen BB6.Agent46CanonicalCut BB6.Agent16Raw44Packed\n'
 (output/(prefix+'Base.lean')).write_text(header+f'''def parent : PartialMachine := {from_codes(data['root'])}
def bound : Nat := {B}
def initialCut : Nat := {data['cut']}
theorem root_ok : parent initialSlot = some (some ⟨true,true,1⟩) := by decide +kernel
theorem nohalt : weightedTNFNoAssignedHalt parent := by
  intro s
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b <;> decide +kernel
theorem support : TNFSupport parent initialCut := by
  intro s t h
  rcases s with ⟨q,b⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b
{support_cases(data['root'])}end {ns}
''')
 root=data['tree'];assert root[0]=='b';n,j,children=root[1:]
 p=slots(data['root']);cut0=data['cut'];kids=[]
 for ix,child in enumerate(children):
  if ix%6>cut0:kids.append('.unresolved');continue
  tag=f'{ix:02}';ngs=[];fars=[];count=0
  def convert(t,p,c):
   nonlocal count
   count+=1;kind=t[0];table=tbl(p)
   if kind=='b':
    n,j,cs=t[1:];assert p[j]=='---';ks=[]
    for i,ct in enumerate(cs):
     if i%6>c:ks.append(('.unresolved',None,[],1));continue
     p2=p.copy();p2[j]=fmt(i);ks.append(convert(ct,p2,max(c,i%6+1)))
    return ('', (n,j),ks,1+sum(k[3] for k in ks))
   if kind=='c':s=f'.closed (.cycle {t[1]} {t[2]} {str(t[3]).lower()} ({t[4]}))'
   elif kind=='l':s=f'.closed (.last {t[1]} {slot(t[2])})'
   elif kind=='s':s=f'.state {t[1]}'
   elif kind=='n':
    assert table==t[1];i=len(ngs);ngs.append(t);name=f'{ns}.NG{tag}';s=f'.closed (.proven {name}.p{i} {name}.never{i})'
   elif kind=='u' and table in far:
    i=len(fars);fars.append((table,*far[table]));name=f'{ns}.FAR{tag}.Leaf{i}';s=f'.closed (.proven {name}.table {name}.never)'
   elif kind=='u' and table in pump:
    name=f'{ns}.Pump.Leaf{pump[table]}';s=f'.closed (.proven {name}.table {name}.never)'
   elif kind in ('u','k'):s='.unresolved'
   else:raise ValueError(t)
   return (s,None,[],1)
  p2=p.copy();p2[j]=fmt(ix);c=max(cut0,ix%6+1);t=convert(child,p2,c)
  ng_src=f'import NGramCertificate\nimport FARCheck\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace {ns}.NG{tag}\nopen BB6Coverage BB6.Agent1NGram\n'
  for i,(_,table,k,edges,ids) in enumerate(ngs):
   K=2**k;rows=[[] for _ in range(12)]
   for a in ids:rows[a//(K*K)].append(a%(K*K))
   ng_src+=f'\ndef p{i} : PartialMachine := {from_codes(table)}\ndef c{i} : Cert := ⟨{k-1}, {mask(edges[0])}, {mask(edges[1])}, #[{", ".join(map(trie,rows))}]⟩\ntheorem ok{i} : check p{i} c{i} = true := by decide +kernel\ntheorem never{i} (m : Machine) (hm : compatible p{i} m) : NeverHalts m := never p{i} c{i} ok{i} m hm\n'
  ng_src+=f'end {ns}.NG{tag}\n';(output/(prefix+'NG'+tag+'.lean')).write_text(ng_src)
  far_src=f'import Raw44RemainingFAR\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace {ns}.FAR{tag}\nopen BB6Coverage BB6Coverage.FAR BB6.Agent16Raw44RemainingFAR\n'
  for i,(table,_,d,rev,dfa) in enumerate(fars):
   rhs='(reflectPartial table)' if rev else 'table';proof='reflectNever m (try_sound (reflectPartial table) 0 dfa checked (reflectTable m) (reflectCompatible table m hm))' if rev else 'try_sound table 0 dfa checked m hm'
   far_src+=f'\nnamespace Leaf{i}\n-- {table}\ndef table : PartialMachine := {from_codes(table)}\ndef dfa : List (Fin {d}) := [{",".join(dfa)}]\ntheorem checked : (fastTryDfa {rhs} 0 dfa).isSome = true := by decide +kernel\ntheorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=\n  {proof}\nend Leaf{i}\n'
  far_src+=f'end {ns}.FAR{tag}\n';(output/(prefix+'FAR'+tag+'.lean')).write_text(far_src)
  chunks=[];index=0;part_modules=[]
  imports=f'import {prefix}Base\nimport {prefix}NG{tag}\nimport {prefix}FAR{tag}\n'+(f'import {prefix}Pump\n' if pump else '')
  body_header=header[header.index('set_option'):]
  def dump_part(label,content,deps):
   module=f'{prefix}Part{tag}_{label}';part_modules.append(module)
   (output/(module+'.lean')).write_text(imports+''.join(f'import {mod}\n' for mod in deps)+body_header+'\n'.join(content)+f'\nend {ns}\n')
  def render(t):
   if not t[2]:return t[0]
   n,j=t[1];return f'.split {n} {slot(j)} (byCutMove [\n'+',\n'.join(map(render,t[2]))+'\n])'
  def part(t,p,c,label):
   nonlocal index
   if t[3]<=threshold:
    chunks.append(f'def {label} : Cut :=\n{render(t)}\ntheorem {label}_checked : Agent46CanonicalCut.check {B} {p} {c} {label} = true :=\n  fast_sound (show fast {B} {p} {c} {label} = true by decide +kernel)\n')
    if complete:chunks.append(f'theorem {label}_closed : closedCut {c} {label} = true := by decide +kernel\n')
    return
   n,j=t[1];s=slot(j);names=[]
   for i,ct in enumerate(t[2]):
    if i%6>c:names.append('.unresolved');continue
    index+=1;name=f'kid{tag}_chunk{index}';names.append(name)
    if t[3]>1800 and ct[3]>450:
     start=len(chunks);depstart=len(part_modules);part(ct,f'(refine {p} {s} (some {move(i)}))',max(c,i%6+1),name)
     deps=part_modules[depstart:];del part_modules[depstart:]
     dump_part(name,chunks[start:],deps);del chunks[start:]
    else:part(ct,f'(refine {p} {s} (some {move(i)}))',max(c,i%6+1),name)
   order=[q+offset for q in range(6) for offset in (0,6,12,18)]
   chunks.append(f'def {label}_kids : Move → Cut := byCutMove [{",".join(names)}]\ndef {label} : Cut := .split {n} {s} {label}_kids\ntheorem {label}_each (mv : Move) :\n  (if mv.next.val ≤ {c} then Agent46CanonicalCut.check {B} (refine {p} {s} (some mv)) (nextCut {c} mv) ({label}_kids mv) else true) = true := by\n  rcases mv with ⟨w,r,q⟩\n  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega\n  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl\n  all_goals cases w <;> cases r\n'+''.join(f'  · {"rfl" if names[i]==".unresolved" else "exact "+names[i]+"_checked"}\n' for i in order)+f'theorem {label}_checked : Agent46CanonicalCut.check {B} {p} {c} {label} = true :=\n  split_checked {B} {p} {c} {n} {s} {label}_kids (by decide +kernel) {label}_each\n')
   if complete:
    chunks.append(f'theorem {label}_each_closed (mv : Move) : (if mv.next.val ≤ {c} then closedCut (nextCut {c} mv) ({label}_kids mv) else true) = true := by\n  rcases mv with ⟨w,r,q⟩\n  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega\n  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl\n  all_goals cases w <;> cases r\n'+''.join(f'  · {"rfl" if names[i]==".unresolved" else "exact "+names[i]+"_closed"}\n' for i in order)+f'theorem {label}_closed : closedCut {c} {label} = true := by\n  change allMoves (fun mv => if mv.next.val ≤ {c} then closedCut (nextCut {c} mv) ({label}_kids mv) else true) = true\n  exact allMoves_of _ {label}_each_closed\n')
  name='kid'+tag;part(t,f'(refine parent {slot(j)} (some {move(ix)}))',c,name);kids.append(name)
  imports+=''.join(f'import {mod}\n' for mod in part_modules)
  src=imports+body_header+ '\n'.join(chunks)+f'\n#print axioms {name}_checked\nend {ns}\n';(output/(prefix+'Kid'+tag+'.lean')).write_text(src)
  print(prefix,tag,'nodes',count,'ngram',len(ngs),'FAR',len(fars),'chunks',len(chunks),flush=True)
 # The root uses the same structural join. Its exact remaining list is exposed.
 imports=''.join(f'import {prefix}Kid{i:02}\n' for i,x in enumerate(kids) if x!='.unresolved')
 order=[q+offset for q in range(6) for offset in (0,6,12,18)];s=slot(j)
 src=imports+header[header.index('set_option'):]+f'''def kids : Move → Cut := byCutMove [{",".join(kids)}]
def tree : Cut := .split {n} {s} kids
theorem kids_checked (mv : Move) :
  (if mv.next.val ≤ initialCut then Agent46CanonicalCut.check bound (refine parent {s} (some mv)) (nextCut initialCut mv) (kids mv) else true) = true := by
  rcases mv with ⟨w,r,q⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
'''+''.join(f'  · {"rfl" if kids[i]==".unresolved" else "exact "+kids[i]+"_checked"}\n' for i in order)+f'''theorem checked : Agent46CanonicalCut.check bound parent initialCut tree = true :=
  split_checked bound parent initialCut {n} {s} kids (by decide +kernel) kids_checked

theorem frontier (m : Machine) (hm : TNFQuotientCompatible parent m) :
    WeightedBound bound m ∨ ∃ e ∈ residuals parent initialCut tree, TNFQuotientCompatible e.2 m :=
  Agent46CanonicalCut.sound bound parent initialCut tree (by decide) support root_ok nohalt checked m hm
#print axioms frontier
'''
 if complete:
  src+=f'''theorem kids_closed (mv : Move) : (if mv.next.val ≤ initialCut then closedCut (nextCut initialCut mv) (kids mv) else true) = true := by
  rcases mv with ⟨w,r,q⟩
  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases w <;> cases r
'''+''.join(f'  · {"rfl" if kids[i]==".unresolved" else "exact "+kids[i]+"_closed"}\n' for i in order)+f'''theorem tree_closed : closedCut initialCut tree = true := by
  change allMoves (fun mv => if mv.next.val ≤ initialCut then closedCut (nextCut initialCut mv) (kids mv) else true) = true
  exact allMoves_of _ kids_closed

theorem complete (m : Machine) (hm : compatible parent m) : WeightedBound bound m := by
  let e : StatePerm := ⟨id,id,by intro s; rfl,by intro s; rfl⟩
  have hrename : renameTable e m = m := by
    funext s
    simp [renameTable,e,renameMove]
  have hq : TNFQuotientCompatible parent m := ⟨e,rfl,by rw [hrename]; exact hm⟩
  rcases frontier m hq with h | ⟨x,hx,_⟩
  · exact h
  · rw [residuals_empty_of_closedCut tree_closed] at hx
    simp at hx

theorem cover : Cover (WeightedBound bound) parent := Cover.leaf parent complete
#print axioms cover
'''
 else:src+=f'#eval (residuals parent initialCut tree).length\n#eval openMass {data["holes"]} initialCut tree\n'
 src+=f'end {ns}\n'
 (output/(prefix+'Assembled.lean')).write_text(src)
 print('bound',B,'root',data['root'])
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);p.add_argument('--prefix',required=True);p.add_argument('--far-dir',type=Path);p.add_argument('--pump-file',type=Path);p.add_argument('--threshold',type=int,default=97);a=p.parse_args();emit(json.loads(a.input.read_text()),a.output,a.prefix,a.far_dir,a.pump_file,a.threshold)
