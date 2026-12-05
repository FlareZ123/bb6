/* Exact A-to-A finite language certificate for F01's last one-hole machine.
 * Discovery: saturate two lazy deterministic push automata with whole local
 * A-return rewrites. The final DFA certificate is independently checked by Lean;
 * no part of this discovery algorithm is trusted by the theorem. */
const literal="1RB0LF1RC0RE0RD1RA1LE---0LA0RA1RA0LB";
const defaultMacros=[
 ["0","000","11","01",5,true],
 ["0","001","","",0,false],
 ["0","010","0111","",3,true],
 ["0","011","1111","",3,true],
 ["0","10","01","0",3,true],
 ["0","110","0001","",3,true],
 ["0","111","1001","",3,true],
 ["10","","01","",2,true],
 ["110","","1","01",6,true],
 ["111","","0","00",4,true]
];
const rev=s=>[...s].reverse().join("");
const mark=s=>rev(s.slice(1))+(s[0]==="1"?"b":"a");
const toRules=ms=>ms.map(([l,r,L,R,c,s])=>[mark(l)+r,s?mark(L)+R:null,c]);
const macros=defaultMacros,rules=toRules(macros);
function discover(k=8,cap=20,mod=6,maxConfigs=100000,ruleset=rules,descriptor=null){
 const initial=descriptor?descriptor[0]:[],key=descriptor?descriptor[2]:st=>st.map(x=>x.join(":")).join(",");
 if(descriptor&&key(descriptor[1](initial,0))!==key(initial))throw Error("descriptor not blank invariant");
 const ids=[new Map([[key(initial),0]]),new Map([[key(initial),0]])];
 const push=[[[0,-1]],[[0,-1]]],inv=[[[new Set([0]),new Set()]],[[new Set([0]),new Set()]]],watch=[[[new Set(),new Set()]],[[new Set(),new Set()]]];
 const vals=[[initial],[initial]];
 const seen=new Map(),jobs=[],queue=[],pending=new Set();
 const ruleList=ruleset.map(([s,t,n])=>{
  let i=s.search(/[ab]/),j=t===null?-1:t.search(/[ab]/);
  return [s[i],rev(s.slice(0,i)),s.slice(i+1),t===null?null:t[j],t===null?"":t.slice(0,j),t===null?"":rev(t.slice(j+1)),n];
 });
 function enqueue(j){if(!pending.has(j)){pending.add(j);queue.push(j)}}
 function add(a,l,r){const key=a+","+l+","+r;if(seen.has(key))return;seen.set(key,[a,l,r]);
  if(seen.size>maxConfigs)throw Error("configuration cap");
  for(let i=0;i<ruleList.length;i++)if(ruleList[i][0]===a){jobs.push([a,l,r,i]);enqueue(jobs.length-1)}}
 function step(st,b){if(descriptor)return descriptor[1](st,b);if(st.length===0)return b?[[b,1]]:[];
  let [a,n]=st.at(-1);
  if(a===b)return [...st.slice(0,-1),[b,n<cap+mod?n+1:cap+1]];
  return [...st,[b,1]].slice(-k);
 }
 function ps(s,u,b){let v=push[s][u][b];if(v>=0)return v;
  const st=step(vals[s][u],b),idkey=key(st);
  v=ids[s].get(idkey);
  if(v===undefined){v=vals[s].length;ids[s].set(idkey,v);vals[s].push(st);push[s].push([-1,-1]);inv[s].push([new Set(),new Set()]);watch[s].push([new Set(),new Set()]);}
  push[s][u][b]=v;inv[s][v][b].add(u);for(const j of watch[s][v][b])enqueue(j);return v;
 }
 function pop(s,u,bs,j){let S=new Set([u]);for(const c of bs){let b=+c,U=new Set();for(const x of S){watch[s][x][b].add(j);for(const y of inv[s][x][b])U.add(y)}S=U;if(!S.size)break}return S}
 add("a",0,0);
 for(let qi=0;qi<queue.length;qi++){
  let j=queue[qi];pending.delete(j);let [a,l,r,i]=jobs[j],[_,sl,sr,b,dl,dr]=ruleList[i];
  const L=pop(0,l,sl,j);if(!L.size)continue;const R=pop(1,r,sr,j);if(!R.size)continue;
  if(b===null)throw Error("unsafe abstract configuration "+[l,r]);
  for(let u of L){let v=u;for(const bit of dl)v=ps(0,v,+bit);
   for(let w of R){let x=w;for(const bit of dr)x=ps(1,x,+bit);add(b,v,x)}
  }
 }
 return {push,inv,seen:[...seen.values()],iterations:queue.length};
}
function minimize(T,F){
 let cls=T.map((_,i)=>F.has(i)?1:0);
 while(true){let m=new Map(),next=T.map((row,q)=>{let key=[cls[q],...row.map(x=>cls[x])].join(",");if(!m.has(key))m.set(key,m.size);return m.get(key)});
  let done=m.size===new Set(cls).size;cls=next;if(done)break;
 }
 let reps=new Map();cls.forEach((c,i)=>reps.set(c,i));
 return {T:[...Array(reps.size)].map((_,i)=>T[reps.get(i)].map(x=>cls[x])),F:new Set([...F].map(q=>cls[q]))};
}
function joint({push,inv,seen}){
 const pairs=new Map();for(const [a,l,r] of seen){const key=a+","+l;if(!pairs.has(key))pairs.set(key,new Set());pairs.get(key).add(r)}
 const todo=[["L",0]],ids=new Map([["L,0",0]]),T=[],F=new Set();
 const get=st=>{let key=st[0]+","+String(st[1]);if(!ids.has(key)){ids.set(key,todo.length);todo.push(st)}return ids.get(key)};
 const right=S=>["R",[...new Set(S)].sort((a,b)=>a-b)];
 const dead=right([]);
 for(let i=0;i<todo.length;i++){let [ty,v]=todo[i],row;
  if(ty==="L")row=[...push[0][v].map(x=>x<0?dead:["L",x]),...["a","b"].map(a=>right(pairs.get(a+","+v)??[]))];
  else {if(v.includes(0))F.add(i);row=[...([0,1].map(b=>right(v.flatMap(x=>[...inv[1][x][b]])))),dead,dead]}
  T.push(row.map(get));
 }
 return {...minimize(T,F),rawStates:T.length};
}
function certificate(T,F,ruleset=rules){
 const run=(q,w)=>{for(const c of w)q=T[q]["01ab".indexOf(c)];return q};
 const P=new Set([0]);for(const q of P)for(let b=0;b<2;b++)P.add(T[q][b]);
 const live=new Set(F),rev=T.map(()=>[]);for(let q=0;q<T.length;q++)for(let b=0;b<2;b++)rev[T[q][b]].push(q);
 for(const q of live)for(const p of rev[q])live.add(p);
 const D=new Set(T.map((_,q)=>q).filter(q=>!live.has(q)));
 if(!F.has(run(0,"a"))||T[0][0]!==0||[...F].some(q=>!F.has(T[q][0])))throw Error("blank/padding failed");
 const todo=[],pairs=new Set();
 function add(q,r){if(D.has(q)||q===r)return;const key=q+","+r;if(!pairs.has(key)){pairs.add(key);todo.push([q,r])}}
 for(const q of P)for(const [s,t] of ruleset){let x=run(q,s);if(t===null){if(!D.has(x))throw Error("unsafe DFA")}else add(x,run(q,t))}
 for(const [q,r] of todo){if(F.has(q)&&!F.has(r))throw Error("rewrite not closed");for(let b=0;b<2;b++)add(T[q][b],T[r][b])}
 return {P:[...P].sort((a,b)=>a-b),D:[...D].sort((a,b)=>a-b),pairs:todo.sort((a,b)=>a[0]-b[0]||a[1]-b[1])};
}
function leanSource(T,F,C,opts={}){
 const literal=opts.literal??"1RB0LF1RC0RE0RD1RA1LE---0LA0RA1RA0LB",macros=opts.macros??defaultMacros,ns=opts.namespace??"BB6.Agent30Raw133F01Last";
 const N=T.length,mask=S=>[...S].reduce((a,q)=>a|(1n<<BigInt(q)),0n).toString();
 const bool=s=>"["+[...s].map(x=>x==="1"?"true":"false").join(",")+"]";
 const tree=(L,R,ms)=>{
  const one=ms.find(m=>m[0]===L&&m[1]===R);
  if(one){if(ms.length!==1)throw Error("nonprefix leaves");return "(.leaf ⟨"+one.slice(0,4).map(bool).join(",")+","+one[4]+","+one[5]+"⟩)"}
  const left=ms.every(m=>m[0].length>L.length),right=ms.every(m=>m[1].length>R.length);
  if(!left&&!right)throw Error("incomplete partition");
  const side=left?0:1,base=left?L:R;
  const branch=b=>{let next=base+b,rows=ms.filter(m=>m[side].startsWith(next));if(!rows.length)throw Error("missing branch");return tree(left?next:L,left?R:next,rows)};
  return "(."+ (left?"left":"right")+" "+branch("0")+" "+branch("1")+")";
 };
 const parent=literal.match(/.{3}/g).map(t=>t==="---"?"none":"some ⟨"+(t[0]==="1")+","+(t[1]==="R")+","+(t.charCodeAt(2)-65)+"⟩").join(", ");
 return "import HardRootChecks\nimport CorrelatedBlankCore\nimport F02CorrelatedProof\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\nnamespace "+ns+"\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot\nopen BB6Coverage.Agent31Pump BB6.CorrelatedMacro BB6.CorrelatedSection\nopen BB6.CorrelatedPeriodic\n\ndef parent : PartialMachine := forgetHaltRows (literal ["+parent+"])\n\ndef tree : Tree := "+tree("","",macros)+"\n\n"+
 "def trans : Array (Array (Fin "+N+")) := #[\n"+T.map((r,q)=>"  #["+[...r,q].join(",")+"]").join(",\n")+"]\n"+
 "def symbolIndex : Sym → Nat\n  | .zero => 0\n  | .one => 1\n  | .a => 2\n  | .b => 3\n  | .stop => 4\n"+
 "def acceptMask : Nat := "+mask(F)+"\ndef preMask : Nat := "+mask(C.P)+"\ndef deadMask : Nat := "+mask(C.D)+"\n"+
 "def dfa : DFA "+N+" := ⟨0,fun q s => (trans[q.val]?.getD #[])[symbolIndex s]?.getD 0, fun q => acceptMask.testBit q.val⟩\n"+
 "def pre (q : Fin "+N+") : Bool := preMask.testBit q.val\n"+
 "def dead (q : Fin "+N+") : Bool := deadMask.testBit q.val\n"+
 "def pairs : List (Fin "+N+" × Fin "+N+") := ["+C.pairs.map(x=>"("+x.join(",")+")").join(",")+"]\n"+
 "def certificate : Cert "+N+" := BB6.CorrelatedBlank.sparseCert pre dead pairs\n\n"+
 "theorem tree_checked : tree.valid parent [] [] = true := by decide +kernel\n"+
 "theorem shapes_checked : shapesOK tree = true := by decide +kernel\n"+
 "theorem zero_checked : dfa.next dfa.start .zero = dfa.start := by decide +kernel\n"+
 "theorem pad_checked : BB6.CorrelatedBlank.rightPadOK dfa = true := by decide +kernel\n"+
 "theorem pre_checked : preOK dfa certificate = true := by decide +kernel\n"+
 "theorem dead_checked : deadOK dfa certificate = true := by decide +kernel\n"+
 "theorem pairs_checked : pairs.all (BB6.CorrelatedBlank.pairCheck dfa certificate) = true := by decide +kernel\n"+
 "theorem good_checked : goodOK dfa certificate = true :=\n  BB6.CorrelatedBlank.sparse_goodOK dfa pre dead pairs dead_checked pairs_checked\n"+
 "theorem rules_checked : tree.leaves.all (BB6.CorrelatedBlank.macroOK dfa certificate) = true := by decide +kernel\n"+
 "theorem blank_checked : accepts dfa (encode [false] []) = true := by decide +kernel\n\n"+
 "theorem entry : BB6.CorrelatedBlank.Section dfa ⟨0,[],[]⟩ :=\n  ⟨[false],[],by simp,⟨rfl,stack_blank 1,stack_refl _⟩,blank_checked⟩\n"+
 "theorem section_progress (z : Z0) (hz : BB6.CorrelatedBlank.Section dfa z) :\n  ∃ k z', 0 < k ∧ run0 parent k z = some z' ∧ BB6.CorrelatedBlank.Section dfa z' :=\n  BB6.CorrelatedBlank.step dfa certificate parent tree tree_checked shapes_checked pre_checked dead_checked good_checked rules_checked zero_checked pad_checked z hz\n"+
 "theorem never (m : Machine) (hm : compatible parent m) : NeverHalts m :=\n  BB6.Agent10F02Correlated.never_of_section parent (BB6.CorrelatedBlank.Section dfa) 0 _ rfl entry section_progress m hm\n"+
 "theorem cover (B : Nat) : Cover (WeightedBound B) parent := by\n  apply Cover.leaf\n  intro m hm\n  exact weighted_never B m (never m hm)\n"+
 "#print axioms tree_checked\n#print axioms good_checked\n#print axioms rules_checked\n#print axioms never\n#print axioms cover\nend "+ns+"\n";
}
function generate(){
 const c=discover(),j=joint(c),C=certificate(j.T,j.F);
 return {stats:{configurations:c.seen.length,leftStates:c.push[0].length,rightStates:c.push[1].length,iterations:c.iterations,rawDFA:j.rawStates,dfa:j.T.length,prefix:C.P.length,accept:j.F.size,dead:C.D.length,inclusionPairs:C.pairs.length},source:leanSource(j.T,j.F,C)};
}

/** Exact first-return prefix tree, obtained by symbolic execution.
 * Unsafe leaves include actual missing instructions and capped cases.
 * A proof is emitted only if every such leaf is excluded by the DFA. */
function deriveMacros(machine,{depth=14,steps=80,leaves=8192}={}){
 const p=machine.match(/.{3}/g);
 if(p.length!==12||p.some(x=>x!=="---"&&!/^[01][LR][A-F]$/.test(x)))throw Error("bad table");
 const out=[];
 function go(li,ri){
  if(out.length>=leaves)throw Error("macro leaf cap");
  let l=li,r=ri,q=0,n=0;
  function branch(side){
   if(li.length+ri.length>=depth){out.push([li,ri,"","",0,false]);return}
   for(let b of ["0","1"])go(side===0?li+b:li,side===1?ri+b:ri);
  }
  for(;;){
   if(!l.length){branch(0);return}
   if(q===0&&n>0){out.push([li,ri,l,r,n,true]);return}
   if(n>=steps){out.push([li,ri,"","",0,false]);return}
   let m=p[2*q+Number(l[0])];
   if(m==="---"){out.push([li,ri,"","",0,false]);return}
   if(m[1]==="R"&&!r.length){branch(1);return}
   q=m.charCodeAt(2)-65;n++;
   if(m[1]==="R"){l=r[0]+m[0]+l.slice(1);r=r.slice(1)}
   else {r=m[0]+r;l=l.slice(1)}
  }
 }
 go("","");return out;
}
function solve(machine,namespace,opts={}){
 const ms=deriveMacros(machine,opts);
 if(!ms.some(m=>m[5])||ms.some(m=>!m[0].length))throw Error("no usable positive return partition");
 const rs=toRules(ms);
 const c=discover(opts.k??8,opts.cap??20,opts.mod??6,opts.maxConfigs??100000,rs,opts.descriptor??null),j=joint(c),C=certificate(j.T,j.F,rs);
 return {stats:{macros:ms.length,safe:ms.filter(m=>m[5]).length,configurations:c.seen.length,leftStates:c.push[0].length,rightStates:c.push[1].length,iterations:c.iterations,rawDFA:j.rawStates,dfa:j.T.length,prefix:C.P.length,accept:j.F.size,dead:C.D.length,inclusionPairs:C.pairs.length},source:leanSource(j.T,j.F,C,{literal:machine,macros:ms,namespace})};
}

if(typeof require!=="undefined"&&require.main===module){
 const o=generate();require("node:fs").writeFileSync(process.argv[2]||"F01LastCorrelated.lean",o.source);console.log(JSON.stringify(o.stats));
}
module.exports={generate,discover,joint,certificate,rules,macros,deriveMacros,solve};
