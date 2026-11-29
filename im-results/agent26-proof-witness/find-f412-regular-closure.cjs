// Learn a finite local language and check all macro tail continuations using DFA product.
// Reproduce the exact four candidate schedules, without external packages.
function search(keys){
function step(t,z){let [q,l,r]=z,b=l[0]||"0";if(b==="?")return null;let m=t[2*q+Number(b)];if(m==="---")return null;let Q=m.charCodeAt(2)-65,w=m[0];if(m[1]==="L")return [Q,l.slice(1),w+r];let c=r[0]||"0";if(c==="?")return null;return [Q,c+w+l.slice(1),r.slice(1)]}
const norm=w=>{let a=[];for(let x of w){if(typeof x==="string"){if(!x)continue;if(typeof a.at(-1)==="string")a[a.length-1]+=x;else a.push(x)}else a.push(x)}return a};
const pre=w=>typeof w[0]==="string"?w[0]:"";
const drop=(w,k)=>{if(!k)return w;let p=pre(w);if(k>p.length)throw Error("drop");return norm([p.slice(k),...w.slice(1)])};
const ev=(w,n)=>w.map(x=>typeof x==="string"?x:x.p.repeat(n)).join("");
const slope=w=>w.reduce((s,x)=>s+(typeof x==="string"?0:x.p.length),0);
const eq=(a,b)=>slope(a)===slope(b)&&ev(a,0)===ev(b,0)&&ev(a,1)===ev(b,1);
const encode=w=>w.map(x=>typeof x==="string"?x:`${x.p}:1:0`).join(".");
const enc=z=>[z[0],encode(z[1]),encode(z[2])].join("/");
function symstep(t,[q,l,r]){let lp=pre(l),rp=pre(r);if(!lp&&l.length)return null;let b=lp[0]||"0";if(b==="?")return null;let m=t[2*q+Number(b)];if(!m||m==="---")return null;let Q=m.charCodeAt(2)-65,w=m[0];if(m[1]==="L")return [Q,lp?drop(l,1):[],norm([w,...r])];if((!rp&&r.length)||rp[0]==="?")return null;return [Q,norm([(rp[0]||"0")+w,...(lp?drop(l,1):[])]),rp?drop(r,1):[]]}
function sweep(t,[q,l,r],d){let pop=d==="L"?l:r,push=d==="L"?r:l;let p=pre(pop),j=p?1:0;if(typeof pop[j]!=="object"||p.length>100||p.includes("?"))return null;let P=pop[j].p,other=pre(push);for(let k=0;k<=Math.min(other.includes("?")?other.indexOf("?"):other.length,100);k++){let a=other.slice(0,k),lp=d==="L"?p:a,rp=d==="L"?a:p;let z=d==="L"?[q,lp+P+"?",rp+"?"]:[q,lp+"?",rp+P+"?"];for(let c=1;c<=Math.max(150,12*P.length+60);c++){z=step(t,z);if(!z)break;if(z[0]!==q)continue;let pp=d==="L"?z[1]:z[2],oo=d==="L"?z[2]:z[1];if(pp!==p+"?"||!oo.startsWith(a)||!oo.endsWith("?"))continue;let O=oo.slice(a.length,-1);if(O.length!==P.length||O.includes("?"))continue;let tail=pop.slice(j+1),rest=drop(push,k),u=norm([p,...tail]),v=norm([a,{p:O},...rest]);return {z:d==="L"?[q,u,v]:[q,v,u],data:[d,lp,rp,P+":1:0",O,c,encode(d==="L"?tail:rest),encode(d==="L"?rest:tail)].join("/")}}}return null}
function prove(t,C,target){let z=C,stages=[],fixed=0,seen=new Set();for(let i=0;i<5000;i++){if(i&&z[0]===target[0]&&eq(z[1],target[1])&&eq(z[2],target[2])){if(fixed)stages.push([String(fixed),enc(z)]);return stages}let e=enc(z);if(seen.has(e)||e.length>2000)return null;seen.add(e);let s=sweep(t,z,"L")||sweep(t,z,"R");if(s){if(fixed)stages.push([String(fixed),enc(z)]);fixed=0;z=s.z;stages.push([s.data,enc(z)]);if(stages.length>100)return null;continue}let u=symstep(t,z);if(!u)return null;z=u;fixed++}return null}
function macro(t,C){let z=C,stages=[],fixed=0,seen=new Set();for(let i=0;i<5000;i++){if(i&&z[0]===5&&!z[2].length){if(fixed)stages.push([String(fixed),enc(z)]);return {dst:z[1],stages}}let e=enc(z);if(seen.has(e)||e.length>2000)return {loop:e};seen.add(e);let sw=sweep(t,z,"L")||sweep(t,z,"R");if(sw){if(fixed)stages.push([String(fixed),enc(z)]);fixed=0;z=sw.z;stages.push([sw.data,enc(z)]);if(stages.length>100)return {long:e};continue}let u=symstep(t,z);if(!u)return {blocked:enc(z),q:z[0],l:pre(z[1]),r:pre(z[2]),stages,fixed};z=u;fixed++}return null}return {macro,norm,enc,step,ev};}
const lib=search([]);
function closure(lib,key){
const {macro,norm,step,ev,enc}=lib,P="011",t=key.match(/.{3}/g);
const trie=[];
for(let parity=1;parity<=2;parity++){
function node(u){if(u.startsWith(P))return;let C=[5,norm([P.repeat(parity),{p:P.repeat(2)},u+"?"]),[]],r=macro(t,C);if(r?.dst){trie.push({parity,u,any:true,out:r.dst,src:enc(C),stages:r.stages});return}let exactC=[5,norm([P.repeat(parity),{p:P.repeat(2)},u]),[]],exact=macro(t,exactC);trie.push({parity,u,any:false,out:exact?.dst||null,src:enc(exactC),stages:exact?.stages,why:exact?.blocked||"unknown"});
if(r?.q===0&&r.l.startsWith("1")){trie.push({parity,u,any:true,out:null,why:r.blocked});return}
if(u.length>=12){trie.push({parity,u,any:true,out:null,why:r?.blocked||"unknown"});return}node(u+"0");node(u+"1");}
node("");
}
let samples=[],z=[0,"",""];for(let n=0;n<5000000;n++){if(z[0]===5&&!z[2]&&z[1].startsWith(P))samples.push(z[1]);z=step(t,z);if(!z)break}
const results=[];
for(let K=8;K<=30;K++){
let start="^".repeat(K-1),allowed=new Set();function add(w){let a=start+w+"$";for(let i=K-1;i<a.length;i++)allowed.add(a.slice(i-K+1,i+1))}for(let w of samples)add(w);
const move=(s,c)=>s!==null&&allowed.has(s+c)?(s+c).slice(1):null,read=(s,w)=>{for(let c of w){s=move(s,c);if(s===null)return null}return s},accept=s=>move(s,"$")!==null;
function tail(a,b,u){if(a===null)return null;let q=[[a,b,"",u.slice(0,3)]],visited=new Set();for(let [x,y,w,v] of q){let k=x+"|"+y+"|"+v;if(visited.has(k))continue;visited.add(k);if(v.startsWith(P))continue;if(accept(x)&&(y===null||!accept(y)))return w;for(let c of "01"){let u=move(x,c);if(u!==null)q.push([u,move(y,c),w+c,(v+c).slice(0,3)])}}return null}
let iter=0,reason=null,used=0,initial=allowed.size;
for(;iter<200;iter++){
let bads=[],tested=0;used=0;
for(let r of trie){
let {parity,u,any,out}=r;
let in0=P.repeat(parity),inP=P.repeat(2),prefix="",period="",suffix="";
if(out){let j=out.findIndex(x=>typeof x!=="string");if(j<0){prefix=out.join("")}else{prefix=out.slice(0,j).join("");period=out[j].p;suffix=out.slice(j+1).join("");if(out.slice(j+1).some(x=>typeof x!=="string"))throw Error("multi repeat")};if(any){if(!suffix.endsWith("?")){if(!prefix.endsWith("?"))throw Error("lost tail");prefix=prefix.slice(0,-1)}else suffix=suffix.slice(0,-1)}}
let a=read(start,in0),b=out?read(start,prefix):null,seen=new Set();let active=false;
for(let n=0;;n++){let id=a+"|"+b;if(seen.has(id))break;seen.add(id);if(a===null)break;let x=read(a,u),y=read(b,suffix),w=null;if(any)w=tail(x,y,u);else if(accept(x)&&!accept(y))w="";if(w!==null){let input=in0+inP.repeat(n)+u+w,output=out?prefix+period.repeat(n)+suffix+w:null;bads.push({n,u,any,input,output,why:r.why});break}tested++;a=read(a,inP);b=read(b,period);}
}
if(bads.length===0){reason={closed:true,tested};break}let unsafe=bads.find(x=>!x.output);if(unsafe){reason={unsafe,bads:bads.length};break}
let before=allowed.size;for(let r of bads)add(r.output);if(allowed.size===before){reason={stuck:bads.slice(0,2)};break}
}
results.push({K,initial,allowed:allowed.size,iter,reason});
if(reason?.closed)return {key,K,allowed:[...allowed].sort(),trie,results,samples:samples.length};
}
return {key,results,samples:samples.length}
}
if(typeof module!=='undefined')module.exports={closure,lib};
