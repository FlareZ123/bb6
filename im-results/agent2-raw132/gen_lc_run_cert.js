// Node.js: deterministic untrusted discovery and Lean certificate generation.
function generate(){
function closure(variant,depth=3,limit=200000){const table=(variant?"1RB0LA1RC1RA0RD1RB0RE0RF1LC---1LF0LA":"1RB0LA1RC1RA0RD0LB0RE0RF1LC---1LF0LA").match(/.../g);
function plan(l,r){let ll=l.slice(0,1),rr=r.slice(0,2);let ls=ll.map(k=>"1".repeat(k)+"0").join(""),rs=rr.map(([z,o])=>"0".repeat(z)+"1".repeat(o)).join("");const lmore=l.length>=1,rmore=r.length>=2;if(lmore)ls+="x";if(rmore)rs+="x";let t=new Map([[0,"0"]]),h=0,q=0;for(let i=0;i<ls.length;i++)t.set(-i-1,ls[i]);for(let i=0;i<rs.length;i++)t.set(i+1,rs[i]);for(let n=0;n<10000;n++){let a=t.get(h)||"0";if(n&&q===0&&a==="0"){let lo=Math.min(h,...t.keys()),hi=Math.max(h,...t.keys()),L="",R="";for(let i=h-1;i>=lo;i--)L+=t.get(i)||"0";for(let i=h+1;i<=hi;i++)R+=t.get(i)||"0";if(lmore&&!L.endsWith("x"))throw Error("L marker");if(rmore&&!R.endsWith("x"))throw Error("R marker");if(lmore)L=L.slice(0,-1);else L=L.replace(/0+$/,"");if(rmore)R=R.slice(0,-1);else R=R.replace(/0+$/,"");if(lmore&&L&&!L.endsWith("0"))throw Error("unaligned L");if(rmore&&R&&!R.endsWith("1"))throw Error("unaligned R");let lp=L.match(/1*0|1+$/g)?.map(s=>s.replace(/0$/,"").length)||[],rp=R.match(/0*1+/g)?.map(s=>[s.match(/^0*/)[0].length,s.match(/1+$/)[0].length])||[];return {lp,rp,dl:ll.length,dr:rr.length,n}}if(a==="x")throw Error("touch sentinel");let v=table[q*2+Number(a)];if(v==="---")throw Error("hole");t.set(h,v[0]);h+=v[1]==="R"?1:-1;q=v.charCodeAt(2)-65;}throw Error("timeout")}
let states=new Map(),edges=[new Map(),new Map()],waiting=[new Map(),new Map()],queue=[],seenQ=new Set(),plans=new Map();let key=JSON.stringify;function en(k){if(!seenQ.has(k)){queue.push(k);seenQ.add(k)}}function add(l,r){let k=key([l,r]);if(!states.has(k)){states.set(k,[l,r]);en(k)}}function edge(i,a,b){let k=key(a),v=edges[i].get(k);if(!v){v=new Map();edges[i].set(k,v)}let kb=key(b);if(!v.has(kb)){v.set(kb,b);for(let s of waiting[i].get(k)||[])en(s)}}function pop(i,p,n,s){if(!n)return [p];let k=key(p);if(!waiting[i].has(k))waiting[i].set(k,new Set());waiting[i].get(k).add(s);return [...(edges[i].get(k)?.values()||[])].flatMap(t=>pop(i,t,n-1,s))}function push(i,word,tail){for(let j=word.length-1;j>=0;j--){let p=[word[j],...tail.slice(0,depth-1)];edge(i,p,tail);tail=p}return tail}edge(0,[],[]);edge(1,[],[]);add([],[]);for(let i=0;i<queue.length;i++){let s=queue[i];seenQ.delete(s);let [l,r]=states.get(s);let p=plan(l,r);let ctx=key([l.slice(0,1),r.slice(0,2)]);if(plans.has(ctx)&&key(plans.get(ctx))!==key(p))throw Error("plan not consistent");plans.set(ctx,p);let L=pop(0,l,1,s),R=pop(1,r,2,s);for(let lt of L)for(let rt of R)add(push(0,p.lp,lt),push(1,p.rp,rt));if(states.size>limit)throw Error("limit");}return{states:[...states.values()],edges:edges.map(e=>[...e].flatMap(([a,bs])=>[...bs.values()].map(b=>[JSON.parse(a),b]))),plans:[...plans].map(([ctx,p])=>[JSON.parse(ctx),p])}}
const results=[closure(0),closure(1)];
const list=(xs,f=String)=>"["+xs.map(f).join(",")+"]",block=b=>`(${b[0]},${b[1]})`,right=r=>list(r,block),stack=s=>`(${list(s[0])},${right(s[1])})`,pv=p=>`⟨${list(p.lp)},${right(p.rp)},${p.n}⟩`,items=(xs,f)=>"[\n  "+xs.map(f).join(",\n  ")+"\n  ]";
let cert=`import Raw132LCRunKernel

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LCRunCert
open BB6.Agent2Raw132LDRunKernel (Block Stacks pref)
open BB6.Agent2Raw132LCRunKernel

`;
for(let v=0;v<2;v++){let x=results[v];cert+=`def plan${v} : Planner
${x.plans.map(([s,p])=>`  | ${stack(s)} => some ${pv(p)}`).join("\n")}
  | _ => none

def cert${v} : Certificate where
  states := ${items(x.states,stack)}
  leftEdges := ${items(x.edges[0],([a,b])=>`(${list(a)},${list(b)})`)}
  rightEdges := ${items(x.edges[1],([a,b])=>`(${right(a)},${right(b)})`)}

def contexts${v} : List Stacks := ${items(x.plans.map(([s,p])=>s),stack)}

theorem contexts${v}_checked : cert${v}.states.all (fun s => contexts${v}.contains (context s.1 s.2)) = true := by decide

`}
cert+=`def plan (v : Bool) : Planner := if v then plan1 else plan0
def cert (v : Bool) : Certificate := if v then cert1 else cert0
def contexts (v : Bool) : List Stacks := if v then contexts1 else contexts0

theorem checked (v : Bool) : check (plan v) (cert v) = true := by cases v <;> decide

theorem context_mem (v : Bool) (l : List Nat) (r : List Block) (hs : Good (cert v) (l,r)) :
    context l r ∈ contexts v := by
  have hh : (cert v).states.all (fun s => (contexts v).contains (context s.1 s.2)) = true := by
    cases v
    · exact contexts0_checked
    · exact contexts1_checked
  have h := List.all_eq_true.mp hh (pref l,pref r) hs.1
  have h := List.contains_iff_mem.mp h
  simpa only [context_pref] using h

#print axioms checked
#print axioms context_mem
end BB6.Agent2Raw132LCRunCert
`;
let bridge=`import Raw132LCRunCert
import Raw132LDRunBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace BB6.Agent2Raw132LCRunBridge
open BB6Coverage BB6Coverage.Agent31Pump
open BB6.Agent2Raw132LDRunKernel (Block Stacks)
open BB6.Agent2Raw132LCRunKernel
open BB6.Agent2Raw132LCRunCert
open BB6.Agent2Raw132LDRunBridge (Equiv equiv_run equiv_symm equiv_trans leftWord rightWord)

def table (v : Bool) : PartialMachine :=
  if v then FAR.fromCodes [7,0,11,3,13,7,17,21,10,24,22,0]
  else FAR.fromCodes [7,0,11,3,13,4,17,21,10,24,22,0]

def cfg (s : Stacks) : Z0 := ⟨0, false :: leftWord s.1, rightWord s.2⟩

def Realizes (v : Bool) (l : List Nat) (r : List Block) : Prop :=
  ∀ p, macroPlan (plan v) l r = some p → ∃ z,
    0 < p.steps ∧ run0 (table v) p.steps (cfg (l,r)) = some z ∧ Equiv z (cfg (execute p l r))

`;
for(let v=0;v<2;v++){const bool=v?"true":"false",x=results[v];let groups=Array.from({length:2},()=>Array.from({length:3},()=>[]));for(let i=0;i<x.plans.length;i++){const [[l,r],p]=x.plans[i],id=`local${v}_${i.toString().padStart(3,"0")}`;let lv=l.length?`(${l[0]}::lt)`:"[]";let rv=r.length===2?`(${block(r[0])}::${block(r[1])}::rt)`:right(r);let args=(l.length?" (lt : List Nat)":"")+(r.length===2?" (rt : List Block)":"");bridge+=`theorem ${id}${args} : Realizes ${bool} ${lv} ${rv} := by
  intro p hp
  change some (${pv(p)} : Plan) = some p at hp
  injection hp with he
  subst p
  exact ⟨_, by decide, rfl, ⟨rfl,rfl,rfl⟩⟩

`;groups[l.length][r.length].push({id,l,r})}
bridge+=`theorem bridge${v} (l : List Nat) (r : List Block) (hs : Good cert${v} (l,r)) : Realizes ${bool} l r := by
  have h : context l r ∈ contexts${v} := context_mem ${bool} l r hs
  cases l with
`;
for(let l=0;l<=1;l++){let i="    ";bridge+=l===0?"  | nil =>\n":"  | cons k lt =>\n";bridge+=i+"cases r with\n";for(let r=0;r<=2;r++){let j=i+(r===0?"  ":"    ");if(r===0)bridge+=i+"| nil =>\n";else if(r===1)bridge+=i+"| cons a t =>\n"+i+"  cases t with\n"+i+"  | nil =>\n";else bridge+=i+"  | cons b rt =>\n";let indent=j+"  ";let rows=groups[l][r];if(r>=1)bridge+=indent+"rcases a with ⟨r0,s0⟩\n";if(r===2)bridge+=indent+"rcases b with ⟨r1,s1⟩\n";bridge+=indent+`simp [context,contexts${v}] at h\n`;if(!rows.length){continue}
if(l===0&&r===0){bridge+=indent+`exact ${rows[0].id}\n`;continue}
let pat=l?(r===0?"rfl":r===1?"⟨rfl,rfl,rfl⟩":"⟨rfl,⟨rfl,rfl⟩,rfl,rfl⟩"):(r===1?"⟨rfl,rfl⟩":"⟨⟨rfl,rfl⟩,rfl,rfl⟩");bridge+=indent+"rcases h with "+rows.map(()=>pat).join(" | ")+"\n";for(let row of rows)bridge+=indent+(rows.length>1?"· ":"")+`exact ${row.id}${l?" lt":""}${r===2?" rt":""}\n`;
}}
bridge+="\n"}
bridge+=`theorem bridge (v : Bool) (l : List Nat) (r : List Block) (hs : Good (cert v) (l,r)) : Realizes v l r := by
  cases v
  · exact bridge0 l r hs
  · exact bridge1 l r hs

theorem live (v : Bool) (k : Nat) :
    ∃ (t : Nat) (s : Stacks) (z : Z0), k ≤ t ∧ Good (cert v) s ∧
      run0 (table v) t ⟨0,[],[]⟩ = some z ∧ Equiv z (cfg s) := by
  induction k with
  | zero =>
    exact ⟨0,([],[]),⟨0,[],[]⟩,by omega,good_start (plan v) (cert v) (checked v),rfl,⟨rfl,rfl,rfl⟩⟩
  | succ k ih =>
    obtain ⟨t,⟨l,r⟩,z,ht,hg,hr,he⟩ := ih
    obtain ⟨p,hp,hg'⟩ := good_step (plan v) (cert v) (checked v) (l,r) hg
    obtain ⟨z',hn,hr',he'⟩ := bridge v l r hg p hp
    obtain ⟨w,hw,hew⟩ := equiv_run (table v) p.steps (equiv_symm he) hr'
    exact ⟨t+p.steps,execute p l r,w,by omega,hg',join0 hr hw,equiv_trans (equiv_symm hew) he'⟩

#print axioms bridge
#print axioms live

end BB6.Agent2Raw132LCRunBridge
`;
return {cert,bridge,counts:results.map(x=>[x.states.length,x.edges[0].length,x.edges[1].length,x.plans.length])};
}
const fs=require('fs');const r=generate();fs.writeFileSync('Raw132LCRunCert.lean',r.cert);fs.writeFileSync('Raw132LCRunBridge.lean',r.bridge);console.log(r.counts);
