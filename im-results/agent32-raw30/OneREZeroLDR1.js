/* Independently indexed symbolic sweep discovery; exact witnesses checked by AutoN. */
function multi(){
const table="1RB---1RC1RF0RD1RE1LB1LD0LD0RB1RA0LF",t=table.match(/.../g);
const ones=n=>"1".repeat(n),zeros=n=>"0".repeat(n),tail="1111110";
const block=(s,i)=>[s,i],lit=s=>[s],conf=r=>[1,[""],r];
const S=(a,b)=>conf([ones(a),block("1111",0),zeros(b),block("0",1),tail]);
const V=(a,b)=>conf(["111111000"+ones(a),block("11111111",0),zeros(b),block("00",1),tail]);
const rules=[
{name:"sGrow",start:S(8,3),goal:S(12,1),cost:[12,0,34]},
{name:"sOdd",start:conf([ones(8),block("1111",0),"0"+tail]),goal:conf(["111111"+zeros(6),block("0000",0),tail]),cost:[12,0,45]},
{name:"sEven",start:conf([ones(8),block("1111",0),"00"+tail]),goal:conf(["111111"+zeros(12),block("0000",0),tail]),cost:[12,0,77]},
{name:"uGrow",start:conf(["1111110000",block("00",1),tail]),goal:conf(["1111110001110",block("00",1),tail]),cost:[0,0,43]},
{name:"vGrow",start:V(3,3),goal:V(8,1),cost:[24,0,59]},
{name:"vReset",start:conf(["111111000111",block("11111111",0),"0"+tail]),goal:conf([ones(12)+"000",block("00000000",0),tail]),cost:[24,0,54]},
{name:"wGrow",start:V(8,1),goal:V(11,1),cost:[24,0,67]}
];
function step([q,l,r],opaque=false){if(!l&&opaque)return null;let a=t[q*2+(l[0]==="1"?1:0)];if(a==="---")return null;const [b,d,s]=a,q2=s.charCodeAt(0)-65;if(d==="R"&&!r&&opaque)return null;return d==="R"?[q2,(r[0]||"0")+b+l.slice(1),r.slice(1)]:[q2,l.slice(1),b+r]}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),evw=(w,ns)=>w.map((p,i)=>i%2?p[0].repeat(ns[p[1]]):p).join(""),ev=(z,ns)=>[z[0],evw(z[1],ns),evw(z[2],ns)];
function normw(w){let a=w.slice();for(let i=0;i+1<a.length;i+=2){while(a[i]&&a[i+1][0]&&a[i].at(-1)===a[i+1][0].at(-1)){let x=a[i].at(-1);a[i]=a[i].slice(0,-1);a[i+1]=[x+a[i+1][0].slice(0,-1),a[i+1][1]];a[i+2]=x+a[i+2]}}return a}
const norm=z=>[z[0],normw(z[1]),normw(z[2])];
function frames(w){let a=normw(w),out=[a];if(a.length===1)return out;while(a[2]&&a[1][0]&&a[2][0]===a[1][0][0]){let x=a[2][0];a=a.slice();a[0]+=x;a[1]=[a[1][0].slice(1)+x,a[1][1]];a[2]=a[2].slice(1);out.push(a)}return out}
function pop(w){if(!w[0]&&w.length>1)return null;return [w[0][0]||"0",[w[0].slice(1),...w.slice(1)]]}
function push(w,s){return [s+w[0],...w.slice(1)]}
function ps([q,l,r]){let x=pop(l);if(!x)return null;let a=t[q*2+(x[0]==="1"?1:0)];if(a==="---")return null;let [b,d,s]=a,q2=s.charCodeAt(0)-65;if(d==="L")return [q2,x[1],push(r,b)];let y=pop(r);if(!y)return null;return [q2,push(x[1],y[0]+b),y[1]]}
function trace(z,k){let a=[z];for(let i=0;i<k;i++){z=step(z);if(!z)throw Error("query "+i);a.push(z)}return a}
function solve(rule){
const {start,goal,cost:[A,D,B]}=rule,T=[trace(ev(start,[0,0]),B),trace(ev(start,[1,0]),B+A),trace(ev(start,[0,1]),B+D)];
const aligned=(z,b,a,d)=>b<=B&&a<=A&&d<=D&&eq(ev(z,[0,0]),T[0][b])&&eq(ev(z,[1,0]),T[1][b+a])&&eq(ev(z,[0,1]),T[2][b+d]);
if(!aligned(goal,B,A,D))throw Error("bad concrete goal "+rule.name);
function* moves(b,a,d,z){
const lf=frames(z[1]),rf=frames(z[2]);
if(b<B){const f=[z[0],lf.at(-1),rf.at(-1)],g=ps(f);if(g&&aligned(g,b+1,a,d))yield {b:b+1,a,d,z:g,edge:{kind:"step",f,g}}}
for(let side=1;side<=2;side++)for(const s of(side===1?lf:rf)){
if(s.length===1||s[0].length>32)continue;
let [p,[I,idx],...tail]=s;const budget=idx===0?A-a:D-d;if(budget<=0)continue;
for(const o of (side===1?rf:lf))for(let j=0;j<=Math.min(24,o[0].length);j++){
let op=o[0].slice(0,j),ot=[o[0].slice(j),...o.slice(1)];
let c=side===1?[z[0],p+I,op]:[z[0],op,p+I];
for(let k=1;k<=Math.min(180,budget);k++){c=step(c,true);if(!c)break;if(c[0]!==z[0]||c[side]!==p||!c[3-side].startsWith(op))continue;let O=c[3-side].slice(j);if(!O||O.length!==I.length)continue;
let f=side===1?[z[0],s,o]:[z[0],o,s],g=side===1?[z[0],push(tail,p),[op,[O,idx],...ot]]:[z[0],[op,[O,idx],...ot],push(tail,p)];
let aa=a+(idx===0?k:0),dd=d+(idx===1?k:0);if(aligned(g,b,aa,dd))yield {b,a:aa,d:dd,z:g,edge:{kind:"sweep",f,g,k,side,p,I,idx,tail,op,O,ot}}
}
}
}
}
const memo=new Set(),stack=[{b:0,a:0,d:0,z:start,it:null}];
let path=null;while(stack.length){let u=stack.at(-1);if(u.b===B&&u.a===A&&u.d===D&&eq(norm(u.z),norm(goal))){path=stack.slice(1).map(x=>x.edge);break}
if(!u.it){let key=[u.b,u.a,u.d,JSON.stringify(norm(u.z))].join("|");if(memo.has(key)){stack.pop();continue}memo.add(key);if(memo.size>150000)break;u.it=moves(u.b,u.a,u.d,u.z)}
let nx=u.it.next();if(nx.done)stack.pop();else stack.push({...nx.value,it:null})}
if(!path)throw Error("no symbolic path "+rule.name+" visited "+memo.size);
let chunks=[],prev=start;for(const x of path){if(!eq(prev,x.f)){if(!eq(norm(prev),norm(x.f)))throw Error("bad frame");chunks.push({kind:"frame",f:prev,g:x.f})}
if(x.kind==="step"&&chunks.at(-1)?.kind==="steps"&&chunks.at(-1).k<40&&eq(chunks.at(-1).g,x.f)){chunks.at(-1).k++;chunks.at(-1).g=x.g}
else if(x.kind==="step")chunks.push({kind:"steps",f:x.f,g:x.g,k:1});else chunks.push(x);prev=x.g}
if(!eq(prev,goal)){if(!eq(norm(prev),norm(goal)))throw Error("bad endpoint");chunks.push({kind:"frame",f:prev,g:goal})}return chunks;
}
const w=s=>`(w "${s}")`,word=a=>a.length===1?`(.lit ${w(a[0])})`:`(.periodic ${w(a[0])} ${w(a[1][0])} ${a[1][1]} ${word(a.slice(2))})`,pz=z=>`(⟨${z[0]},${word(z[1])},${word(z[2])}⟩ : PZ)`;
let lines=[`import Agent46AutoPumpN
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent32Raw30OneREZeroLDR1
open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.AutoN BB6Coverage.Agent50Zipper
def w (s : String) : List Bool := s.toList.map (· == '1')
def table : PartialMachine := fun s => match s.1.val,s.2 with`];
for(let i=0;i<12;i++){let a=t[i];if(a==="---")continue;lines.push("  | "+(i>>1)+","+(i%2===1?"true":"false")+" => some (some ⟨"+(a[0]==="1"?"true":"false")+","+(a[1]==="R"?"true":"false")+","+(a.charCodeAt(2)-65)+"⟩)")}
lines.push(`  | _,_ => none
theorem stepBlock (k : Nat) (z z' : PZ)
    (h : traceRun table (List.replicate k Action.step) z = some ⟨z',[],k⟩) (ns : Nat → Nat) :
    run0 table k (z.eval ns) = some (z'.eval ns) := by
  simpa [evalCosts] using traceRun_sound table (List.replicate k Action.step) h ns
theorem sweepBlock (op : Action) (idx k : Nat) (z z' : PZ)
    (h : action table op z = some ⟨z',[(idx,k)],0⟩) (ns : Nat → Nat) :
    run0 table (k * ns idx) (z.eval ns) = some (z'.eval ns) := by
  simpa [evalCosts] using action_sound table op h ns
theorem reframe (z z' : PZ) (h : z.norm = z'.norm) (ns : Nat → Nat) :
    run0 table 0 (z.eval ns) = some (z'.eval ns) := by
  have H := congrArg (fun x : PZ => x.eval ns) h
  rw [PZ.norm_sound,PZ.norm_sound] at H
  exact congrArg some H
def exps (a b : Nat) (i : Nat) : Nat := if i=0 then a else b`);
let summary=[];for(const rule of rules){let chunks=solve(rule);summary.push([rule.name,chunks.length,chunks.filter(x=>x.kind==="sweep").length]);let cost=[],hs=[];lines.push(`namespace ${rule.name}`,`def start : PZ := ${pz(rule.start)}`,`def finish : PZ := ${pz(rule.goal)}`);
for(let i=0;i<chunks.length;i++){let x=chunks[i],f=pz(x.f),g=pz(x.g),h="h"+i;hs.push(`(${h} ns)`);
if(x.kind==="steps"){cost.push(""+x.k);lines.push(`theorem ${h} (ns : Nat → Nat) : run0 table ${x.k} (${f}.eval ns) = some (${g}.eval ns) := stepBlock ${x.k} ${f} ${g} (by decide) ns`)}
else if(x.kind==="frame"){cost.push("0");lines.push(`theorem ${h} (ns : Nat → Nat) : run0 table 0 (${f}.eval ns) = some (${g}.eval ns) := reframe ${f} ${g} (by decide) ns`)}
else{let op=x.side===1?`(.left ${w(x.p)} ${w(x.op)} ${w(x.I)} ${w(x.O)} ${word(x.tail)} ${word(x.ot)} ${x.idx} ${x.k})`:`(.right ${w(x.op)} ${w(x.p)} ${w(x.I)} ${w(x.O)} ${word(x.ot)} ${word(x.tail)} ${x.idx} ${x.k})`;
cost.push(`${x.k}*ns ${x.idx}`);lines.push(`theorem ${h} (ns : Nat → Nat) : run0 table (${x.k}*ns ${x.idx}) (${f}.eval ns) = some (${g}.eval ns) := sweepBlock ${op} ${x.idx} ${x.k} ${f} ${g} (by decide) ns`)}
}
const [a,b,c]=rule.cost;lines.push(`theorem advance (ns : Nat → Nat) : run0 table (${a}*ns 0+${b}*ns 1+${c}) (start.eval ns) = some (finish.eval ns) := by`,`  rw [show ${a}*ns 0+${b}*ns 1+${c}=${cost.join("+")} by omega]`,`  exact ${hs.reduce((a,b)=>`(join0 ${a} ${b})`)}`,`end ${rule.name}`);
}
lines.push(`end BB6.Agent32Raw30OneREZeroLDR1`);
return {source:lines.join("\n")+"\n",summary};
}
const r=multi();require('fs').writeFileSync(process.argv[2]||'Raw30OneREZeroLDR1Core.lean',r.source);console.log(JSON.stringify(r.summary));
