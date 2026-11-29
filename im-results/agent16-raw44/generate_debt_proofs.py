import json,sys

def bits(s): return '['+','.join('o' if x=='1' else 'z' for x in s)+']'
def app(s,v): return f'({bits(s)}++{v})'
def b(x): return 'true' if x else 'false'

def gen(d,table,full=True):
 i,(entry,seed),rules,terms,unwinds,start,dfa,acc=d
 def edge(state,c):
  buf,need=state; emit='';steps=[]
  if buf=='C':
   if need:
    if not need.startswith(c):return None
    return ('C',need[1:]),'',[]
   return ('C',''),c,[]
  buf+=c
  while True:
   r=next((v for k,v in rules.items() if buf.startswith(k)),None)
   if r is None:return ((buf,need),emit,steps) if any(k.startswith(buf) for k in (*rules,*terms)) else None
   rem=buf[len(r[1]):]
   if r[0]=='stop': u,v='',r[2]+rem;target='C';rw=None
   else:
    rs,ts=unwinds[r[3]]
    if len(rs)!=1 or ts:return None
    rw=next(iter(rs.values()));u,v,_=rw;target=r[2]+rem
   old=need
   if v.startswith(need):out=v[len(need):];need=u
   elif need.startswith(v):out='';need=u+need[len(v):]
   else:return None
   steps.append((r,rem,rw,old,need,out));emit+=out;buf=target
   if target=='C':return (target,need),emit,steps
 def run(q,w):
  for c in w:q=dfa[q][int(c)]
  return q
 init=(start,('',''),start);rows=[init];seen={init};edges={};finishes={}
 for q,s,out in rows:
  if acc[q]:
   buf,need=s
   raw,k=('',0) if buf=='C' else terms[buf][2:]
   assert raw.startswith(need);f=raw[len(need):];assert acc[run(out,f)];finishes[s]=f,k
  for c in '01':
   j=dfa[q][int(c)]
   if not j:continue
   e=edge(s,c);assert e is not None,(s,c);edges[s,c]=e;t,w,_=e;r=(j,t,run(out,w))
   if r not in seen:seen.add(r);rows.append(r)
 states=[('','')]+sorted({s for _,s,_ in rows}-{('','')});ix={s:j for j,s in enumerate(states)}
 print(i,'states',len(states),'edges',len(edges),'rows',len(rows),file=sys.stderr)
 ns=f'BB6Coverage.Agent16.Raw44Debt{i}'
 P=['import ScanRules','set_option maxRecDepth 1000000','set_option maxHeartbeats 0',f'namespace {ns}','open BB6Coverage Agent31Pump BB6Coverage.Agent35.ScanInvariant BB6Coverage.Agent35.ScanRules','', 'def table : PartialMachine := fun s => match s.1.val,s.2 with']
 t=table.replace('_','')
 for j in range(12):
  w=t[3*j:3*j+3]
  if w!='---':P.append(f'  | {j//2},{b(j%2)} => some (some ⟨{b(w[0]=="1")},{b(w[1]=="R")},{ord(w[2])-65}⟩)')
 P+=['  | _,_ => none', '''theorem condRec (p : PartialMachine) (x y a u v : Bits) (n m : Nat)
    (h₁ : ∀ L R : Bits, run0 p n ⟨1,z::L,x++R⟩ = some ⟨1,z::(a++L),y++R⟩)
    (h₂ : ∀ L R : Bits, run0 p m ⟨1,a++L,u++R⟩ = some ⟨1,L,v++R⟩)
    (w out : Bits) (h : Scan p (y++w) (u++out)) : Scan p (x++w) (v++out) := by
  intro L
  obtain ⟨k,hk⟩ := h (a++L)
  exact ⟨n+k+m,join0 (join0 (h₁ L w) hk) (h₂ L out)⟩''']
 used={r[1]:(r,rw) for _,_,steps in edges.values() for r,rem,rw,old,need,out in steps}
 for x,(r,rw) in used.items():
  if r[0]=='stop':
   _,x,y,k=r;P+=[f'theorem rule{x} (w : Bits) : Scan table ({bits(x)}++w) ({bits(y)}++w) := by',f'  intro L; exact ⟨{k},rfl⟩']
  else:
   _,x,y,a,n=r;u,v,m=rw;P+=[f'theorem rule{x} (w out : Bits) (h : Scan table ({bits(y)}++w) ({bits(u)}++out)) : Scan table ({bits(x)}++w) ({bits(v)}++out) :=',f'  condRec table {bits(x)} {bits(y)} {bits(a)} {bits(u)} {bits(v)} {n} {m} (by intro L R; rfl) (by intro L R; rfl) w out h']
 P+=['def sem (s : Nat) (w v : Bits) : Prop := match s with']+[f'  | {j} => '+(f'w = {bits(need)}++v' if buf=='C' else f'Scan table ({bits(buf)}++w) ({bits(need)}++v)') for j,(buf,need) in enumerate(states)]+['  | _ => False','def tickCore : Tick := fun s b => match s,b with']
 ordered=sorted(edges,key=lambda p:(ix[p[0]],p[1]))
 for s,c in ordered:
  t,w,_=edges[s,c];P+=[f'  | {ix[s]},{b(c=="1")} => some ({ix[t]},{bits(w)})']
 P+=['  | _,_ => none','def finishCore : Finish := fun s => match s with']
 for s in sorted(finishes,key=ix.get):P+=[f'  | {ix[s]} => some {bits(finishes[s][0])}']
 P+=['  | _ => none',f'def tick : Tick := fun s b => if s < {len(states)} then tickCore s b else none',f'def finish : Finish := fun s => if s < {len(states)} then finishCore s else none','theorem tick_sound : ∀ s b t u w v, tick s b = some (t,u) → sem t w v → sem s (b::w) (u++v) := by','  intro s b t u w v h hs',f'  have hcases : {" ∨ ".join([f"s = {j}" for j in range(len(states))]+[f"{len(states)} ≤ s"])} := by omega',f'  rcases hcases with {"|".join(["rfl"]*len(states)+["hlarge"])}',f'  all_goals try (simp only [tick,show ¬s < {len(states)} by omega,if_false] at h)','  all_goals cases b <;> simp [tick,tickCore] at h','  all_goals try (obtain ⟨rfl,rfl⟩ := h)']
 for s,c in ordered:
  t,out,steps=edges[s,c];buf,need=s;tb,tn=t
  if buf=='C':
   P+=[f'  · change w = {bits(tn)}++v at hs',f'    change {bits(c)}++w = {bits(need+out)}++v', '    rw [hs]; rfl'];continue
  if not steps:P+=['  · exact hs'];continue
  if tb=='C':
   P+=[f'  · change w = {bits(tn)}++v at hs','    subst w'];W=app(tn,'v')
  else:
   P+=[f'  · change Scan table ({bits(tb)}++w) ({bits(tn)}++v) at hs'];W='w'
  P+=[f'    change Scan table ({bits(buf+c)}++{W}) ({bits(need+out)}++v)']
  proof='hs';suffix=''
  for r,rem,rw,old,new,o in reversed(steps):
   if r[0]=='stop':proof=f'rule{r[1]} {app(rem,W)}'
   else:
    u,vv,_=rw
    assert new.startswith(u)
    proof=f'rule{r[1]} {app(rem,W)} {app(new[len(u):]+suffix,"v")} (by exact {proof})'
   suffix=o+suffix
  P+=[f'    exact {proof}']
 P+=['theorem finish_sound : ∀ s v, finish s = some v → sem s [] v := by','  intro s v h',f'  have hcases : {" ∨ ".join([f"s = {j}" for j in range(len(states))]+[f"{len(states)} ≤ s"])} := by omega',f'  rcases hcases with {"|".join(["rfl"]*len(states)+["hlarge"])}',f'  all_goals try (simp only [finish,show ¬s < {len(states)} by omega,if_false] at h)','  all_goals simp [finish,finishCore] at h','  all_goals subst v']
 for s in sorted(finishes,key=ix.get):P+=['  · rfl' if s[0]=='C' else f'  · intro L; exact ⟨{finishes[s][1]},rfl⟩']
 P+=['def d : DFA := ⟨#['+','.join(f'({x},{y})' for x,y in dfa)+'], #['+','.join(map(b,acc))+']⟩','def rows : List Row := [',',\n'.join(f'  ⟨{q},{ix[t]},⟨0,{o}⟩⟩' for q,t,o in rows)+']',f'def init : Row := ⟨{start},0,⟨0,{start}⟩⟩','theorem checked : rows.all (rowOK d tick finish rows) = true := by decide +kernel','def stage (w : Bits) : Z0 := ⟨1,[],w⟩',f'def good (c : Z0) : Prop := ∃ w, c=stage w ∧ d.ok (d.run {start} w)=true','theorem closed (c : Z0) (hc : good c) : ∃ k t, 0 < k ∧ good t ∧ run0 table k c = some t := by','  obtain ⟨w,rfl,hw⟩ := hc','  obtain ⟨v,out,hs,he,hskip,hacc⟩ := invariant d tick finish rows sem tick_sound finish_sound','    (by decide +kernel) (by decide +kernel) (by decide +kernel) checked init (by decide +kernel) w hw',f"  have he' : emit d ⟨0,{start}⟩ v = some out := he", "  rw [emit_zero] at he'", "  have ho := Option.some.inj he'", '  subst out', '  change Scan table w v at hs','  obtain ⟨n,hn⟩ := hs []','  cases n with','  | zero => simp [run0] at hn','  | succ n =>', '    exact ⟨n+1,stage v,by omega,⟨_,rfl,hacc⟩,hn⟩',f'theorem first : run0 table {entry} ⟨0,[],[]⟩ = some (stage {bits(seed)}) := by decide +kernel']
 if full:P+=[f'theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=',f'  never_of_invariant table good {entry} (stage {bits(seed)}) first ⟨_,rfl,by decide +kernel⟩ closed m hm','#print axioms never']
 P+=[f'end {ns}'];return '\n'.join(P)+'\n'
if __name__=='__main__':
 d=json.load(open(sys.argv[1]));print(gen(d,sys.argv[2],'--local' not in sys.argv),end='')
