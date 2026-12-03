// Deterministic symbolic certificates for the exact Raw30 1LF row 91 descendants.
// Node: node LF91Sweep.js output.lean [code ...]
const base=["1RB","0LC","1RC","0LB","0RD","0RE","1LB","---","1LF","1RA","1LB","---"];
const cases=[["0LA",1,"11011",8,176,1172,1452,10],["0LC",1,"11011",8,176,1180,1452,10],["0RA",1,"11011",8,176,1186,1452,10],["0RE",1,"11011",8,176,1188,1452,10],["1LB",1,"11011",8,176,1178,1452,10],["1RA",1,"11011",8,176,1182,1452,10],["1RB",1,"11011",8,176,1176,1452,10],["1RC",1,"11011",8,176,1182,1452,10],["1RD",1,"11011",8,176,1172,1452,10],["0RB",1,"11011",6,112,722,1452,10],["0RC",1,"1011",4,48,266,1698,12],["1LA",1,"11011",7,144,874,1452,10],["1RE",1,"1011",5,80,396,2580,15],["0LB",1,"11011",17,352,3972,1452,10],["1LD",1,"11111",12,304,2558,7410,23],["1LF",1,"11111",12,304,2558,7410,23]];
function step(c,t,opaque=false){let [q,L,R]=c;if(!L&&opaque)return null;const a=t[q*2+(L[0]==="1"?1:0)];if(!a||a==="---")return null;const [b,d,s]=a;let q2=s.charCodeAt(0)-65;if(d==="R"&&!R&&opaque)return null;return d==="R"?[q2,(R[0]||"0")+b+L.slice(1),R.slice(1)]:[q2,L.slice(1),b+R]}
function norm(f){let {p,I,s}=f;while(p&&p.at(-1)===I.at(-1)){let b=p.at(-1);p=p.slice(0,-1);I=b+I.slice(0,-1);s=b+s}return JSON.stringify([f.q,f.side,p,I,s,f.other])}
function solve(spec){
const [code,N,right,inc,A,B,entry,seedN]=spec,t=base.slice();t[7]=code;
const tr=(n,k)=>{let c=[3,"1"+"0111".repeat(n),right],a=[c];for(let i=0;i<k;i++){c=step(c,t);if(!c)throw Error("query "+i);a.push(c)}return a};let T=tr(N,B),U=tr(N+1,B+A);
const forms=(b,a)=>{const [q,l,r]=T[b], [q2,L,R]=U[b+a];if(q!==q2)return [];let out=[];for(const [side,x,y,other] of [[0,l,L,r],[1,r,R,l]]){if((side===0?r!==R:l!==L)||y.length!==x.length+4)continue;for(let i=0;i<=x.length;i++)if(x.slice(0,i)===y.slice(0,i)&&x.slice(i)===y.slice(i+4))out.push({q,side,p:x.slice(0,i),I:y.slice(i,i+4),s:x.slice(i),other})}return out};
function symStep(f){let {q,side,p,I,s,other}=f;let l=side===0?p:other,r=side===1?p:other;if(side===0&&!l)return null;const a=t[q*2+(l[0]==="1"?1:0)];if(!a||a==="---")return null;if(a[1]==="R"&&side===1&&!r)return null;let z=step([q,l,r],t);return {q:z[0],side,p:z[side+1],I,s,other:z[2-side]}}
const memo=new Set();let visits=0;let path=[];
const start={q:3,side:0,p:"1"+"0111".repeat(N),I:"0111",s:"",other:right};
const goal={...start,p:"1"+"0111".repeat(N+inc)};
function* moves(b,a,current){
  let ff=forms(b,a).filter(f=>norm(f)===norm(current));
  if(b<B)for(const f of ff.slice().reverse()){let z=symStep(f);if(!z)continue;yield {b:b+1,a,f:z,edge:{kind:"step",f,z}};break}
  if(a<A)for(const f of ff){if(f.p.length>12)continue;for(let j=0;j<=Math.min(12,f.other.length);j++){let op=f.other.slice(0,j),o=f.other.slice(j),z=f.side===0?[f.q,f.p+f.I,op]:[f.q,op,f.p+f.I];for(let k=1;k<=Math.min(48,A-a);k++){z=step(z,t,true);if(!z)break;if(z[0]!==f.q||z[f.side+1]!==f.p||z[2-f.side].length!==op.length+4||!z[2-f.side].startsWith(op))continue;let O=z[2-f.side].slice(j),nextf={q:f.q,side:1-f.side,p:op,I:O,s:o,other:f.p+f.s};if(!forms(b,a+k).some(g=>norm(g)===norm(nextf)))continue;yield {b,a:a+k,f:nextf,edge:{kind:"sweep",f,z:nextf,k,op,O}}}}}
}
const stack=[{b:0,a:0,f:start,edge:null,it:null}];
let found=false;
while(stack.length){
  const u=stack.at(-1);
  if(u.b===B&&u.a===A&&norm(u.f)===norm(goal)){path=stack.slice(1).map(x=>x.edge);found=true;break}
  if(!u.it){
    const key=u.b+"|"+u.a+"|"+norm(u.f);
    if(u.b>B||u.a>A||memo.has(key)){stack.pop();continue}
    memo.add(key);visits++;u.it=moves(u.b,u.a,u.f)
  }
  const next=u.it.next();
  if(next.done){stack.pop();continue}
  stack.push({...next.value,it:null})
}
if(!found)throw Error("No sound symbolic path "+code+" after "+visits+" visits");
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);let chunks=[],prev=start;
for(const x of path){if(!eq(prev,x.f)){if(norm(prev)!==norm(x.f))throw Error("bad frame");chunks.push({kind:"frame",f:prev,z:x.f})}
if(x.kind==="step"&&chunks.at(-1)?.kind==="steps"&&chunks.at(-1).k<80&&eq(chunks.at(-1).z,x.f)){chunks.at(-1).k++;chunks.at(-1).z=x.z}
else if(x.kind==="step")chunks.push({kind:"steps",f:x.f,z:x.z,k:1});
else chunks.push(x);prev=x.z}
if(!eq(prev,goal)){if(norm(prev)!==norm(goal))throw Error("bad endpoint");chunks.push({kind:"frame",f:prev,z:goal})}
let c=[0,"",""],seeds=[];for(let i=0;i<entry;){const start=c,k=Math.min(80,entry-i);for(let j=0;j<k;j++){c=step(c,t);if(!c)throw Error("seed query "+i+" "+j)}seeds.push({start,end:c,k});i+=k}
if(!eq(c,[3,"1"+"0111".repeat(seedN),right]))throw Error("bad seed "+code+" "+JSON.stringify(c));
let ac=chunks.filter(x=>x.kind==="sweep").reduce((n,x)=>n+x.k,0),bc=chunks.filter(x=>x.kind==="steps").reduce((n,x)=>n+x.k,0);if(ac!==A||bc!==B)throw Error("bad clock");
return {spec,t,start,goal,chunks,seeds,visits,summary:{code,inc,A,B,entry,seedN,sweeps:chunks.filter(x=>x.kind==="sweep").length,frames:chunks.filter(x=>x.kind==="frame").length,chunks:chunks.length}}
}
function render(result){
const {spec,t,start,goal,chunks,seeds}=result,[code,N,right,inc,A,B,entry,seedN]=spec;
const w=s=>`(w "${s}")`, lit=s=>`(.lit ${w(s)})`, periodic=f=>`(.periodic ${w(f.p)} ${w(f.I)} ${lit(f.s)})`, pz=f=>`(⟨${f.q},${f.side===0?periodic(f):lit(f.other)},${f.side===1?periodic(f):lit(f.other)}⟩ : PZ)`, z=c=>`(⟨${c[0]},${w(c[1])},${w(c[2])}⟩ : Z0)`;
const name="D"+code;
let lines=[`namespace ${name}`,`def table : PartialMachine := fun s => match s.1.val,s.2 with`];
for(let i=0;i<12;i++){let a=t[i];if(a==="---")continue;lines.push(`  | ${i>>1},${i%2===1?"true":"false"} => some (some ⟨${a[0]==="1"?"true":"false"},${a[1]==="R"?"true":"false"},${a.charCodeAt(2)-65}⟩)`)}
lines.push(`  | _,_ => none`,`def start : PZ := ${pz(start)}`);
let cost=[],hs=[];
for(let i=0;i<chunks.length;i++){let x=chunks[i],f=`${pz(x.f)}`,g=`${pz(x.z)}`,h=`h${i}`;hs.push(h);if(x.kind==="steps"){cost.push(`${x.k}`);lines.push(`theorem ${h} (n : Nat) : run0 table ${x.k} (${f}.eval n) = some (${g}.eval n) :=`,`  stepBlock table ${x.k} ${f} ${g} rfl n`)}
else if(x.kind==="frame"){cost.push("0");lines.push(`theorem ${h} (n : Nat) : run0 table 0 (${f}.eval n) = some (${g}.eval n) :=`,`  reframe table ${f} ${g} rfl n`)}
else{let op=x.f.side===0?`(.left ${w(x.f.p)} ${w(x.op)} ${w(x.f.I)} ${w(x.O)} ${lit(x.f.s)} ${lit(x.f.other.slice(x.op.length))} ${x.k})`:`(.right ${w(x.op)} ${w(x.f.p)} ${w(x.f.I)} ${w(x.O)} ${lit(x.f.other.slice(x.op.length))} ${lit(x.f.s)} ${x.k})`;cost.push(`${x.k}*n`);lines.push(`theorem ${h} (n : Nat) : run0 table (${x.k}*n) (${f}.eval n) = some (${g}.eval n) :=`,`  sweepBlock table ${op} ${x.k} ${f} ${g} rfl n`)}}
let join=hs.map(x=>`(${x} n)`).reduce((a,b)=>`(join0 ${a} ${b})`);
lines.push(`theorem advance (n : Nat) : run0 table (${A}*n+${B}) (start.eval n) = some (start.eval (${inc}+n)) := by`,`  rw [← PZ.grow_sound start ${inc} n]`,`  rw [show ${A}*n+${B}=${cost.join("+")} by omega]`,`  exact ${join}`);
let sh=[];
for(let i=0;i<seeds.length;i++){let s=seeds[i],h=`seed${i}`;sh.push(h);lines.push(`theorem ${h} : run0 table ${s.k} ${z(s.start)} = some ${z(s.end)} := rfl`)}
lines.push(`def family (k : Nat) : Z0 := start.eval (${seedN-N}+${inc}*k)`,`theorem first : run0 table ${entry} ⟨0,[],[]⟩ = some (family 0) := by`,`  exact ${sh.reduce((a,b)=>`(join0 ${a} ${b})`)}`,`theorem growth (k : Nat) : run0 table (${A}*(${seedN-N}+${inc}*k)+${B}) (family k) = some (family (k+1)) := by`,`  simpa only [family,show ${inc}+(${seedN-N}+${inc}*k)=${seedN-N}+${inc}*(k+1) by omega] using advance (${seedN-N}+${inc}*k)`,`theorem never (m : Machine) (hm : compatible table m) : NeverHalts m :=`,`  never_of_growth table family ${entry} (fun k => ${A}*(${seedN-N}+${inc}*k)+${B}) first (by intro; omega) growth m hm`,`#print axioms never`,`end ${name}`,"");return lines.join("\n")
}
const support="import Agent46AutoPump\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace BB6.Agent32Raw30ZeroRELF91Sweep\nopen BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto\n\ndef w (s : String) : List Bool := s.toList.map (· == '1')\n\ntheorem stepBlock (p : PartialMachine) (k : Nat) (z z' : PZ)\n    (h : traceRun p (List.replicate k Action.step) z = some ⟨z',0,k⟩) (n : Nat) :\n    run0 p k (z.eval n) = some (z'.eval n) := by\n  simpa only [Nat.zero_mul,Nat.zero_add] using traceRun_sound p (List.replicate k Action.step) h n\n\ntheorem sweepBlock (p : PartialMachine) (op : Action) (k : Nat) (z z' : PZ)\n    (h : action p op z = some ⟨z',k,0⟩) (n : Nat) :\n    run0 p (k*n) (z.eval n) = some (z'.eval n) := by\n  simpa only [Nat.add_zero] using action_sound p op h n\n\ntheorem reframe (p : PartialMachine) (z z' : PZ) (h : z.norm = z'.norm) (n : Nat) :\n    run0 p 0 (z.eval n) = some (z'.eval n) := by\n  have H := congrArg (fun x : PZ => x.eval n) h\n  rw [PZ.norm_sound,PZ.norm_sound] at H\n  exact congrArg some H\n\n";
function makeModule(results){return support+results.map(render).join("\n")+"\nend BB6.Agent32Raw30ZeroRELF91Sweep\n"}
if(typeof require!=="undefined"&&require.main===module){const wanted=process.argv.slice(3);const results=cases.filter(x=>!wanted.length||wanted.includes(x[0])).map(solve);if(wanted.length&&results.length!==wanted.length)throw Error("unknown variant");for(const r of results)console.log(JSON.stringify(r.summary));const fs=require("fs"),out=process.argv[2]||"Raw30ZeroRELF91Sweep.lean";if(process.env.LF91_SPLIT==="1"){fs.writeFileSync(out.replace(/[^/]+$/, "Raw30ZeroRELF91SweepCore.lean"),support+"\nend BB6.Agent32Raw30ZeroRELF91Sweep\n");fs.writeFileSync(out,"import Raw30ZeroRELF91SweepCore\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace BB6.Agent32Raw30ZeroRELF91Sweep\nopen BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto\n"+results.map(render).join("\n")+"\nend BB6.Agent32Raw30ZeroRELF91Sweep\n")}else fs.writeFileSync(out,makeModule(results));}
