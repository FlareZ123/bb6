/* Exact full-tape correlated language discovery. Lean independently checks the emitted proof. */
function discover(){
const literals=["1RB1LF1RC---0RD0RA1LD0RE1RD0LF0LA0LE","1RB1LF1RC---0RD0RA1LD0RE1RD0LF0LA0LF"],rev=s=>[...s].reverse().join(""),mark=l=>rev(l.slice(1))+(l[0]==="1"?"b":"a"),alphabet="01ab",K=24,mod=2**(2*K),smod=mod/4;
function derive(machine){const p=machine.match(/.{3}/g),out=[];function go(li,ri){let l=li,r=ri,q=0,n=0;function branch(side){if(li.length+ri.length>=10){out.push([li,ri,"","",0,false]);return}for(const b of "01")go(side===0?li+b:li,side===1?ri+b:ri)}for(;;){if(!l.length){branch(0);return}if(q===0&&n>0){out.push([li,ri,l,r,n,true]);return}if(n>=80){out.push([li,ri,"","",0,false]);return}const m=p[2*q+Number(l[0])];if(m==="---"){out.push([li,ri,"","",0,false]);return}if(m[1]==="R"&&!r.length){branch(1);return}q=m.charCodeAt(2)-65;n++;if(m[1]==="R"){l=r[0]+m[0]+l.slice(1);r=r.slice(1)}else{r=m[0]+r;l=l.slice(1)}}}go("","");return out}
const M=derive(literals[0]),M2=derive(literals[1]);if(M.length!==M2.length||M.some((m,i)=>JSON.stringify([m.slice(0,4),m[5]])!==JSON.stringify([M2[i].slice(0,4),M2[i][5]])))throw Error("different rewrite maps");
const rules=M.map(([l,r,L,R,c,s])=>[mark(l)+r,s?mark(L)+R:null,c]),gs=[new Set([0]),new Set([0])];
function addGrams(w){let n=0,phase=0,count=0;for(const ch of w+"0".repeat(K-1)){const a=alphabet.indexOf(ch);n=(n*4+a)%mod;if(a>=2)phase=1;if(!gs[phase].has(n)){gs[phase].add(n);count++}}return count}
const table=literals[0].match(/.{3}/g).map(s=>s==="---"?null:[BigInt(s[0]),s[1]==="R",s.charCodeAt(2)-65]);let q=0,L=0n,R=0n,sections=0,samples=0;
for(let n=0;n<500000;n++){if(q===0){if(sections%30===0){const r=R>>1n;addGrams((L?L.toString(2):"")+(R&1n?"b":"a")+(r?rev(r.toString(2)):""));samples++}sections++}const a=table[2*q+Number(R&1n)];if(!a)throw Error("actual hole");const [w,right,next]=a;if(right){L=(L<<1n)|w;R>>=1n}else{R=((R>>1n)<<2n)|(w<<1n)|(L&1n);L>>=1n}q=next}
function graph(){const ids=new Map([["0,0",0]]),states=[[0,0],null],T=[];function get(ph,v){const key=ph+","+v;if(!ids.has(key)){ids.set(key,states.length);states.push([ph,v])}return ids.get(key)}for(let i=0;i<states.length;i++){if(i===1){T.push([1,1,1,1]);continue}const [phase,v]=states[i],row=[];for(let a=0;a<4;a++){if(a>=2&&phase){row.push(1);continue}const ph=phase||Number(a>=2),n=v*4+a;row.push(gs[ph].has(n)?get(ph,n%smod):1)}T.push(row)}const F=new Set();for(let i=0;i<states.length;i++){if(!states[i]||!states[i][0])continue;let q=i;for(let j=0;j<K-1;j++)q=T[q][0];if(q!==1)F.add(i)}return {T,F}}
function context(T,F){const P=new Map([[0,""]]),queue=[0];for(const q of queue)for(let b=0;b<2;b++){const r=T[q][b];if(!P.has(r)){P.set(r,P.get(q)+b);queue.push(r)}}const inv=T.map(()=>[]);T.forEach((row,i)=>{for(let b=0;b<2;b++)inv[row[b]].push([i,b])});const live=new Map([...F].map(q=>[q,""])),todo=[...F];for(const q of todo)for(const [p,b] of inv[q])if(!live.has(p)){live.set(p,b+live.get(q));todo.push(p)}const run=(q,w)=>{for(const c of w)q=T[q][alphabet.indexOf(c)];return q};return {P,live,run}}
function check(T,F){const {P,live,run}=context(T,F),cache=new Map(),bad=[];function witness(x,y){if(!live.has(x)||x===y)return null;if(!live.has(y))return live.get(x);const seen=new Set([x+","+y]),queue=[[x,y,""]];for(const [a,b,w] of queue){if(F.has(a)&&!F.has(b))return w;for(let i=0;i<2;i++){const u=T[a][i],v=T[b][i],key=u+","+v;if(!live.has(u)||u===v||seen.has(key))continue;if(!live.has(v))return w+i+live.get(u);seen.add(key);queue.push([u,v,w+i])}}return null}for(const [q,pre] of P)for(const [s,t] of rules){const x=run(q,s);if(!live.has(x))continue;if(t===null)throw Error("unsafe language witness "+pre+s+live.get(x));const y=run(q,t),key=x+","+y;if(!cache.has(key))cache.set(key,witness(x,y));const w=cache.get(key);if(w!==null){bad.push(pre+t+w);if(bad.length>=500)return bad}}return bad}
let initial,rounds=0;for(;rounds<300;rounds++){initial=graph();const bad=check(initial.T,initial.F);if(!bad.length)break;let added=0;for(const w of bad)added+=addGrams(w);if(!added)throw Error("no closure progress")}if(rounds===300)throw Error("closure cap");
function minimize(T,F){let cls=T.map((_,i)=>F.has(i)?1:0);for(;;){const m=new Map(),next=T.map((row,q)=>{const key=[cls[q],...row.map(x=>cls[x])].join(",");if(!m.has(key))m.set(key,m.size);return m.get(key)}),done=m.size===new Set(cls).size;cls=next;if(done)break}const reps=new Map();cls.forEach((c,i)=>{if(!reps.has(c))reps.set(c,i)});return {T:Array.from({length:reps.size},(_,i)=>T[reps.get(i)].map(x=>cls[x])),F:new Set([...F].map(q=>cls[q]))}}
const {T,F}=minimize(initial.T,initial.F),N=T.length;if(check(T,F).length)throw Error("minimization failed");const {P,live,run}=context(T,F),D=new Set(T.map((_,i)=>i).filter(i=>!live.has(i))),pairs=[],seen=new Set();if(!F.has(run(0,"a"))||T[0][0]!==0||[...F].some(q=>!F.has(T[q][0])))throw Error("padding");
function add(q,r){const key=q+","+r;if(D.has(q)||q===r||seen.has(key))return;seen.add(key);pairs.push([q,r])}for(const q of P.keys())for(const [s,t] of rules){const x=run(q,s);if(t===null){if(!D.has(x))throw Error("unsafe")}else add(x,run(q,t))}for(const [q,r] of pairs){if(F.has(q)&&!F.has(r))throw Error("inclusion");for(let b=0;b<2;b++)add(T[q][b],T[r][b])}pairs.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
const mask=S=>[...S].reduce((x,q)=>x|(1n<<BigInt(q)),0n).toString(),bool=s=>"["+[...s].map(x=>x==="1"?"true":"false").join(",")+"]";function tree(l,r,idxs){const i=idxs.find(i=>M[i][0]===l&&M[i][1]===r);if(i!==undefined){if(idxs.length!==1)throw Error("nonprefix");const m=M[i],c=m[4]===M2[i][4]?m[4]:`(if variant then ${M2[i][4]} else ${m[4]})`;return `(.leaf ⟨${m.slice(0,4).map(bool).join(",")},${c},${m[5]}⟩)`}const left=idxs.every(i=>M[i][0].length>l.length),right=idxs.every(i=>M[i][1].length>r.length);if(!left&&!right)throw Error("incomplete");const side=left?0:1,base=left?l:r;const b=s=>{const n=base+s,rows=idxs.filter(i=>M[i][side].startsWith(n));if(!rows.length)throw Error("empty");return tree(left?n:l,left?r:n,rows)};return `(.${left?"left":"right"} ${b("0")} ${b("1")})`}
const source=`import HardRootChecks
import CorrelatedBlankCore
import F02CorrelatedProof
import OneHoleFirstQuery
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace BB6.Agent9Raw55OLF0LA213x
open BB6Coverage BB6Coverage.FAR BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot
open BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.CorrelatedSection
open BB6.CorrelatedPeriodic
def parent (variant : Bool) : PartialMachine :=
  if variant then fromCodes [7,22,11,24,13,1,14,17,15,20,0,20]
  else fromCodes [7,22,11,24,13,1,14,17,15,20,0,16]
def tree (variant : Bool) : Tree := ${tree("","",M.map((_,i)=>i))}
def trans : Array (Array (Fin ${N})) := #[
${T.map((r,q)=>"  #["+[...r,q].join(",")+"]").join(",\n")}]
def symbolIndex : Sym → Nat
  | .zero => 0
  | .one => 1
  | .a => 2
  | .b => 3
  | .stop => 4
def acceptMask : Nat := ${mask(F)}
def preMask : Nat := ${mask(P.keys())}
def deadMask : Nat := ${mask(D)}
def dfa : DFA ${N} := ⟨0,fun q s => (trans[q.val]?.getD #[])[symbolIndex s]?.getD 0, fun q => acceptMask.testBit q.val⟩
def pre (q : Fin ${N}) : Bool := preMask.testBit q.val
def dead (q : Fin ${N}) : Bool := deadMask.testBit q.val
def pairs : List (Fin ${N} × Fin ${N}) := [${pairs.map(x=>"("+x.join(",")+")").join(",")}]
def certificate : Cert ${N} := BB6.CorrelatedBlank.sparseCert pre dead pairs
theorem tree_checked (variant : Bool) : (tree variant).valid (parent variant) [] [] = true := by
  cases variant <;> decide +kernel
theorem shapes_checked (variant : Bool) : shapesOK (tree variant) = true := by
  cases variant <;> decide +kernel
theorem zero_checked : dfa.next dfa.start .zero = dfa.start := by decide +kernel
theorem pad_checked : BB6.CorrelatedBlank.rightPadOK dfa = true := by decide +kernel
theorem pre_checked : preOK dfa certificate = true := by decide +kernel
theorem dead_checked : deadOK dfa certificate = true := by decide +kernel
theorem pairs_checked : pairs.all (BB6.CorrelatedBlank.pairCheck dfa certificate) = true := by decide +kernel
theorem good_checked : goodOK dfa certificate = true :=
  BB6.CorrelatedBlank.sparse_goodOK dfa pre dead pairs dead_checked pairs_checked
theorem rules_checked (variant : Bool) :
    (tree variant).leaves.all (BB6.CorrelatedBlank.macroOK dfa certificate) = true := by
  cases variant <;> decide +kernel
theorem blank_checked : accepts dfa (encode [false] []) = true := by decide +kernel
theorem entry : BB6.CorrelatedBlank.Section dfa ⟨0,[],[]⟩ :=
  ⟨[false],[],by simp,⟨rfl,stack_blank 1,stack_refl _⟩,blank_checked⟩
theorem section_progress (variant : Bool) (z : Z0) (hz : BB6.CorrelatedBlank.Section dfa z) :
    ∃ k z', 0 < k ∧ run0 (parent variant) k z = some z' ∧ BB6.CorrelatedBlank.Section dfa z' :=
  BB6.CorrelatedBlank.step dfa certificate (parent variant) (tree variant)
    (tree_checked variant) (shapes_checked variant) pre_checked dead_checked good_checked
    (rules_checked variant) zero_checked pad_checked z hz
theorem never (variant : Bool) (m : Machine) (hm : compatible (parent variant) m) : NeverHalts m :=
  BB6.Agent10F02Correlated.never_of_section (parent variant)
    (BB6.CorrelatedBlank.Section dfa) 0 _ rfl entry (section_progress variant) m hm
theorem cover (variant : Bool) (B : Nat) : Cover (WeightedBound B) (parent variant) := by
  apply Cover.leaf
  intro m hm
  exact weighted_never B m (never variant m hm)
namespace Leaf2133
theorem weighted_codes : Cover (WeightedBound 0)
    (fromCodes [7,22,11,24,13,1,14,17,15,20,0,16]) := cover false 0
#print axioms weighted_codes
end Leaf2133
namespace Leaf2135
theorem weighted_codes : Cover (WeightedBound 0)
    (fromCodes [7,22,11,24,13,1,14,17,15,20,0,20]) := cover true 0
#print axioms weighted_codes
end Leaf2135
#print axioms tree_checked
#print axioms good_checked
#print axioms rules_checked
#print axioms never
end BB6.Agent9Raw55OLF0LA213x
`;
return {source,stats:{sections,samples,rounds,grams:gs.map(s=>s.size),rawStates:initial.T.length,dfa:N,accept:F.size,prefix:P.size,dead:D.size,inclusions:pairs.length,macros:M.length,safe:M.filter(m=>m[5]).length}}
}
if(require.main===module){const o=discover();require('node:fs').writeFileSync(process.argv[2]||'Raw55OLF0LA213xCorrelated.lean',o.source);console.log(JSON.stringify(o.stats))}
module.exports={discover};
