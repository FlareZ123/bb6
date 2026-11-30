// Generate explicit source-checked Lean proofs of every elementary G16 rule.
// Usage: node G16GenerateRules.js [machine number] > G16MxxRules.lean
const receipt=require('./primitive-clock-receipt.json');
function generate(row){
 const V=["p","n","y","q","x","cur","e"],C=n=>[n,0,0,0,0,0,0,0],add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]),eq=(a,b)=>a.every((x,i)=>x===b[i]),zero=a=>a.every(x=>!x),id=String(row.machine).padStart(2,"0"),M="m"+id;
 const expr=(a,env=null)=>{const t=[];for(let j=1;j<a.length;j++)for(let k=0;k<a[j];k++)t.push(env?expr(env[V[j-1]]):V[j-1]);if(a[0]||!t.length)t.push(String(a[0]));return t.length>1?"("+t.join("+")+")":t[0]};
 const B=b=>b?"true":"false",Q=q=>String(q.charCodeAt(0)-65);
 const term=s=>{let [b,n]=s[0];if(typeof b==="string")return b==="Z"?"zero":b;return `(rep ${B(b)} ${expr(n)} ${term(s.slice(1))})`};
 const zterm=s=>`(⟨${Q(s.q)},${term(s.l)},${term(s.r)}⟩ : Z)`;
 const tail=b=>[[b,null]],R=(b,n)=>[[b,n]],join=(...a)=>a.flat();
 function canon(s){let out=[];for(let [b,n] of s){if(typeof b==="string"){if(b==="Z"&&out.length&&out[out.length-1][0]===0)out.pop();out.push([b,null]);continue}if(n.some(x=>x<0))throw Error("negative length");if(zero(n))continue;if(out.length&&out[out.length-1][0]===b)out[out.length-1][1]=add(out[out.length-1][1],n);else out.push([b,n])}return out}
 function norm(s){if(typeof s[0][0]==="string")return {side:s,proof:"rfl"};let [b,n]=s[0],t=norm(s.slice(1)),base=t.proof==="rfl"?"rfl":`(congrArg (rep ${B(b)} ${expr(n)}) ${t.proof})`;if(zero(n))return t;if(b===0&&t.side[0][0]==="Z")return {side:t.side,proof:`(Eq.trans ${base} (rep_false_zero ${expr(n)}))`};if(t.side[0][0]===b){let k=t.side[0][1],u=add(n,k);return {side:[[b,u],...t.side.slice(1)],proof:`(Eq.trans ${base} (mergeRep ${B(b)} ${expr(n)} ${expr(k)} ${expr(u)} ${term(t.side.slice(1))} (by omega)))`}}return {side:[[b,n],...t.side],proof:base}}
 const normZ=z=>({q:z.q,l:canon(z.l),r:canon(z.r)});
 const sideEq=(a,b)=>a.length===b.length&&a.every(([s,n],i)=>s===b[i][0]&&(n===null?b[i][1]===null:eq(n,b[i][1])));
 const same=(a,b)=>a.q===b.q&&sideEq(a.l,b.l)&&sideEq(a.r,b.r);
 function head(s){let [b,n]=s[0];if(b==="Z")return 0;if(typeof b==="string")throw Error("opaque read "+b);if(n[0]===0){let j=n.findIndex((v,i)=>i&&v>0);if(j<0)throw Error("zero run");throw {split:V[j-1]}}return b}
 function pop(s){let b=head(s);if(s[0][0]==="Z")return [0,s];let n=s[0][1];return [b,canon([[b,sub(n,C(1))],...s.slice(1)])]}
 function cfg(f,l,p,r,y,rx){return {q:f,l:join(R(1,r),R(0,C(1)),R(1,p),l),r:join(R(1,C(1)),R(0,C(2)),R(1,y),rx)}}
 function AP(a,cur,l,r){return {q:a,l:join(R(1,cur),l),r}}
 function LS(f,P,r){return {q:f,l:tail("Z"),r:join(R(0,C(1)),R(1,P),R(0,C(2)),R(1,C(1)),r)}}
 function RS(xs){return join(...xs.flatMap(x=>[R(0,C(1)),R(1,C(x))]),tail("Z"))}
 const f=row.f,a=row.a,fam=row.fam;
 const specs={round:["p","n","y"],even:["q","p","y"],odd:["p","y"],cross:["cur","e"],tail:["x","q"],top:["p","y"],ls:["n"],ls1:[],ls2:[],ls3:[],start:[]};
 const tails={round:["L","R"],even:["L","R"],odd:["L","R"],cross:["L","R"],tail:["L"],top:["R"],ls:["R"],ls1:["R"],ls2:["R"],ls3:["R"],start:[]};
 function setup(rule,v){const L=tail("L"),Rr=tail("R"),Z=tail("Z"),A=(k,n=0)=>add(v[k],C(n));
  switch(rule){
  case "round":return [cfg(f,L,A("p"),A("n",2),A("y"),Rr),cfg(f,L,A("p",1),A("n"),A("y",1),Rr)];
  case "even":return [cfg(f,join(R(0,C(1)),R(1,A("q")),L),A("p",fam===1?3:1),C(fam===1?1:0),A("y"),Rr),cfg(f,L,A("q",fam===1?1:0),A("p"),C(fam===1?2:1),join(R(0,C(1)),R(1,A("y",fam===1?1:0)),Rr))];
  case "odd":return [cfg(f,L,A("p"),C(fam===1?2:1),A("y"),Rr),AP(a,A("y",3),join(R(0,C(1)),R(1,A("p",fam===1?2:1)),L),Rr)];
  case "cross":return [AP(a,A("cur"),L,join(R(0,C(1)),R(1,A("e",2)),Rr)),AP(a,A("e",fam===1?1:2),join(R(0,C(1)),R(1,A("cur",fam===1?1:0)),L),Rr)];
  case "tail":return [AP(a,C(fam),join(R(0,C(1)),R(1,C(4)),R(0,C(1)),R(1,C(6)),R(0,C(1)),R(1,A("x",3)),R(0,C(1)),R(1,A("q")),L),Z),cfg(f,L,A("q",fam===1?1:0),A("x",fam===1?4:7),C(fam===1?2:1),RS([6,4,2]))];
  case "top":return [cfg(f,Z,A("p",1),C(fam===1?1:0),A("y"),Rr),LS(f,A("p",1),join(R(0,C(1)),R(1,A("y",fam===1?1:0)),Rr))];
  case "ls":return [LS(f,A("n",4),Rr),cfg(f,Z,C(1),A("n",1),C(2),Rr)];
  case "ls1":return [LS(f,C(fam===1?1:2),Rr),AP(a,C(fam===1?3:4),RS([1]),Rr)];
  case "ls2":return [LS(f,C(fam===1?2:3),Rr),null];
  case "ls3":return [LS(f,C(3),Rr),AP(a,C(4),RS([2]),Rr)];
  case "start":return [{q:"A",l:Z,r:Z},AP(a,C(fam),RS([4,6,9,10]),Z)];
 }}
 const table=row.table.replaceAll("_","").match(/.{3}/g).map(x=>x==="---"?null:[+x[0],row.mirror?(x[1]==="L"?"R":"L"):x[1],x[2]]);
 function simulate(rule,env){
  const [rawStart,rawEnd]=setup(rule,env),start=normZ(rawStart),target=rawEnd?normZ(rawEnd):null;
  let s=start,steps=[],cost=C(0);
  for(let i=0;i<2200;i++){
   if(i&&target&&same(s,target))return {start,target,rawStart,rawEnd,steps,cost};
   let b=head(s.r),t=table[2*Number(Q(s.q))+b];if(!t){if(!target)return {start,target:s,rawStart,rawEnd:null,steps,cost,halt:b};throw Error("unexpected halt")}
   let [w,d,q]=t,rawIn,rawOut,lemma,n;
   const [_,rt]=pop(s.r);
   if(b===1&&w===1&&q===s.q&&d==="R"){
    n=s.r[0][1];const rr=s.r.slice(1);rawIn=s;rawOut={q,l:join(R(1,n),s.l),r:rr};lemma=`right_sweep ${M} ${Q(q)} ${expr(n)} ${term(s.l)} ${term(rr)} rfl`;
   }else if(b===1&&w===1&&q===s.q&&d==="L"){
    const k=s.l[0][0]===1?s.l[0][1]:C(0),l=zero(k)?s.l:s.l.slice(1),[a,lt]=pop(l);n=add(k,C(1));rawIn={q,l:join(R(1,k),R(a,C(1)),lt),r:join(R(1,C(1)),rt)};rawOut={q,l:lt,r:join(R(a,C(1)),R(1,n),rt)};lemma=`left_sweep ${M} ${Q(q)} ${expr(k)} ${B(a)} ${term(lt)} ${term(rt)} rfl`;
   }else if(d==="R"){
    n=C(1);rawIn={q:s.q,l:s.l,r:join(R(b,C(1)),rt)};rawOut={q,l:join(R(w,C(1)),s.l),r:rt};lemma=`right_one ${M} ${Q(s.q)} ${Q(q)} ${B(b)} ${B(w)} ${term(s.l)} ${term(rt)} rfl`;
   }else{
    const [a,lt]=pop(s.l);n=C(1);rawIn={q:s.q,l:join(R(a,C(1)),lt),r:join(R(b,C(1)),rt)};rawOut={q,l:lt,r:join(R(a,C(1)),R(w,C(1)),rt)};lemma=`left_one ${M} ${Q(s.q)} ${Q(q)} ${B(a)} ${B(b)} ${B(w)} ${term(lt)} ${term(rt)} rfl`;
   }
   if(!same(s,normZ(rawIn)))throw Error("input normalization mismatch");
   let next=normZ(rawOut);steps.push({s,next,rawIn,rawOut,lemma,n});cost=add(cost,n);s=next;
  }throw Error("target not reached");
 }
 let leafCount=0,stepCount=0,branchCount=0;const stat={};
 const move=x=>x==="---"?"none":`some ⟨${B(+x[0])},${B(x[1]==="R")},${Q(x[2])}⟩`;
 let code=`import G16TapeKernel\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option linter.unusedVariables false\nnamespace G16M${id}Rules\nopen BB6Coverage G16TapeKernel\n\ndef literal (xs : List Transition) : Machine := fun s => xs[2*s.1.val+(if s.2 then 1 else 0)]?.getD none\n\ndef ${M}Original : Machine := literal [${row.table.replaceAll("_","").match(/.{3}/g).map(move).join(",")}]\ndef ${M} : Machine := ${row.mirror?`reflectTable ${M}Original`:`${M}Original`}\n\nprivate theorem mergeRep (b : Bool) (n k u : Nat) (s : Side) (h : n+k=u) : rep b n (rep b k s)=rep b u s := by rw [← rep_add,h]\n\n`;
 function leaf(rule,env,r,indent){leafCount++;stepCount+=r.steps.length;const line=s=>indent+s+"\n";let out="";
  const expected=row.counts[rule],normCost=expected.reduce((t,v,j)=>j===0?add(t,C(v)):v?add(t,env[V[j-1]].map(x=>x*v)):t,C(0));if(!eq(normCost,r.cost))throw Error(`cost mismatch ${rule}`);
  const init=`zrun ${M} ${expr(expected,env)} ${zterm(r.rawStart)}`;
  if(r.rawEnd)out+=line(`change ${init} = some ${zterm(r.rawEnd)}`);else out+=line(`change ∃ w, ${init} = some w ∧ ${M} (w.q,w.r 0)=none`);
  if(r.rawEnd===null){out+=line(`refine ⟨${zterm(r.target)}, ?_, ?_⟩`);out+=line("·");indent+="  ";out+=line("");} 
  function ln(s){return indent+s+"\n"}
  // The source and target sides are normalized using explicit equalities.
  function sideProofs(raw,pre){let o="",names=[];for(const side of ["l","r"]){let n=norm(raw[side]);if(term(raw[side])!==term(n.side)){let name=pre+side;o+=ln(`have ${name} : ${term(raw[side])} = ${term(n.side)} := ${n.proof}`);names.push(name)}}return {o,names}}
  const before=sideProofs(r.rawStart,"in");out+=before.o;let after={o:"",names:[]};if(r.rawEnd){after=sideProofs(r.rawEnd,"out");out+=after.o;}
  if(before.names.length||after.names.length)out+=ln(`simp only [${[...before.names,...after.names].join(",")}]`);
  if(expr(expected,env)!==expr(r.cost))out+=ln(`rw [show ${expr(expected,env)} = ${expr(r.cost)} by omega]`);
  for(let j=0;j<r.steps.length;j++){let t=r.steps[j];out+=ln(`have h${j} : zrun ${M} ${expr(t.n)} ${zterm(t.s)} = some ${zterm(t.next)} := by`);indent+="  ";let a=sideProofs(t.rawIn,"a"),b=sideProofs(t.rawOut,"b");out+=a.o+b.o;out+=ln(`have t := ${t.lemma}`);out+=ln(`change zrun ${M} ${expr(t.n)} ${zterm(t.rawIn)} = some ${zterm(t.rawOut)} at t`);out+=ln(a.names.length||b.names.length?`simpa only [${[...a.names,...b.names].join(",")}] using t`:"exact t");indent=indent.slice(0,-2);}
  function tree(lo,hi){if(hi-lo===1)return `h${lo}`;let m=lo+Math.floor((hi-lo)/2);return `(join ${tree(lo,m)} ${tree(m,hi)})`}
  // Sum equality is established by the kernel's Presburger solver.
  const sum=(lo,hi)=>{if(hi-lo===1)return expr(r.steps[lo].n);let m=lo+Math.floor((hi-lo)/2);return `(${sum(lo,m)}+${sum(m,hi)})`};
  out+=ln(`have h := ${tree(0,r.steps.length)}`);
  if(sum(0,r.steps.length)!==expr(r.cost))out+=ln(`rw [show ${sum(0,r.steps.length)} = ${expr(r.cost)} by omega] at h`);
  out+=ln("exact h");
  if(!r.rawEnd){indent=indent.slice(0,-2);out+=ln("· rfl")}
  return out;
 }
 function gen(rule,env,indent,depth){if(depth>28)throw Error("excess splits");let r;try{r=simulate(rule,env)}catch(e){if(!e.split)throw e;const k=e.split;branchCount++;const a=env[k];const v=a.slice();v[V.indexOf(k)+1]=0;const w=add(a,C(1));return `${indent}cases ${k} with\n${indent}| zero =>\n`+gen(rule,{...env,[k]:v},indent+"  ",depth+1)+`${indent}| succ ${k} =>\n`+gen(rule,{...env,[k]:w},indent+"  ",depth+1)}return leaf(rule,env,r,indent)}
 for(const [rule,vars] of Object.entries(specs)){if(rule==="ls3"&&fam===2)continue;const env=Object.fromEntries(vars.map(v=>{let a=C(0);a[V.indexOf(v)+1]=1;return [v,a]}));const [s,t]=setup(rule,env),before=leafCount,bsteps=stepCount;const params=(vars.length?` (${vars.join(" ")} : Nat)`:"")+(tails[rule].length?` (${tails[rule].join(" ")} : Side)`:"");let stmt=`theorem ${rule}_source${params} :\n    `;const zs=`zrun ${M} ${expr(row.counts[rule])} ${zterm(s)}`;stmt+=t?`${zs} = some ${zterm(t)} := by\n`:`∃ w, ${zs} = some w ∧ ${M} (w.q,w.r 0)=none := by\n`;code+=stmt+gen(rule,env,"  ",0)+"\n";stat[rule]={leaves:leafCount-before,steps:stepCount-bsteps};}
 code+=Object.keys(stat).map(k=>`#print axioms ${k}_source`).join("\n")+`\nend G16M${id}Rules\n`;
 return {code,stat,leafCount,stepCount,branchCount};
}
const row=receipt.rows.find(r=>r.machine===Number(process.argv[2]||1));
if(!row)throw Error('machine 1..16 required');
process.stdout.write(generate(row).code);
