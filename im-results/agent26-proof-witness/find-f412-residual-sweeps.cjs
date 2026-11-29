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
function symstep(t,[q,l,r]){let lp=pre(l),rp=pre(r);if(!lp&&l.length)return null;let b=lp[0]||"0",m=t[2*q+Number(b)];if(m==="---")return null;let Q=m.charCodeAt(2)-65,w=m[0];if(m[1]==="L")return [Q,lp?drop(l,1):[],norm([w,...r])];if(!rp&&r.length)return null;return [Q,norm([(rp[0]||"0")+w,...(lp?drop(l,1):[])]),rp?drop(r,1):[]]}
function sweep(t,[q,l,r],d){let pop=d==="L"?l:r,push=d==="L"?r:l;let p=pre(pop),j=p?1:0;if(typeof pop[j]!=="object"||p.length>35)return null;let P=pop[j].p,other=pre(push);for(let k=0;k<=Math.min(other.length,35);k++){let a=other.slice(0,k),lp=d==="L"?p:a,rp=d==="L"?a:p;let z=d==="L"?[q,lp+P+"?",rp+"?"]:[q,lp+"?",rp+P+"?"];for(let c=1;c<=Math.max(150,12*P.length+60);c++){z=step(t,z);if(!z)break;if(z[0]!==q)continue;let pp=d==="L"?z[1]:z[2],oo=d==="L"?z[2]:z[1];if(pp!==p+"?"||!oo.startsWith(a)||!oo.endsWith("?"))continue;let O=oo.slice(a.length,-1);if(O.length!==P.length||O.includes("?"))continue;let tail=pop.slice(j+1),rest=drop(push,k),u=norm([p,...tail]),v=norm([a,{p:O},...rest]);return {z:d==="L"?[q,u,v]:[q,v,u],data:[d,lp,rp,P+":1:0",O,c,encode(d==="L"?tail:rest),encode(d==="L"?rest:tail)].join("/")}}}return null}
function prove(t,C,target){let z=C,stages=[],fixed=0,seen=new Set();for(let i=0;i<5000;i++){if(i&&z[0]===target[0]&&eq(z[1],target[1])&&eq(z[2],target[2])){if(fixed)stages.push([String(fixed),enc(z)]);return stages}let e=enc(z);if(seen.has(e)||e.length>2000)return null;seen.add(e);let s=sweep(t,z,"L")||sweep(t,z,"R");if(s){if(fixed)stages.push([String(fixed),enc(z)]);fixed=0;z=s.z;stages.push([s.data,enc(z)]);if(stages.length>100)return null;continue}let u=symstep(t,z);if(!u)return null;z=u;fixed++}return null}
let found=[],stats=[];
for(let [idx,key] of keys.entries()){let t=key.match(/.{3}/g),z=[0,"",""],groups=new Map(),tried=new Set(),attempt=0,hit=null;for(let n=0;n<150000&&!hit;n++){let [q,l,r]=z;if(Math.min(l.length,r.length)<=4&&Math.max(l.length,r.length)>=2&&Math.max(l.length,r.length)<=300){let left=l.length>=r.length,w=left?l:r,short=left?r:l,g=`${q}/${left}/${short}`;let a=groups.get(g)||[];for(let j=a.length-1;j>=Math.max(0,a.length-22)&&!hit;j--){let [v,tt]=a[j],d=w.length-v.length;if(d<=0||d>60)continue;let urec=a.slice(0,j).reverse().find(x=>x[0].length===v.length-d);if(!urec)continue;let [u,t0]=urec;for(let k=0;k<=u.length&&!hit;k++){let P=v.slice(k,k+d);if(v!==u.slice(0,k)+P+u.slice(k)||w!==u.slice(0,k)+P+P+u.slice(k))continue;let W=norm([u.slice(0,k),{p:P},u.slice(k)]),T=norm([u.slice(0,k)+P,{p:P},u.slice(k)]),C=left?[q,W,norm([short])]:[q,norm([short]),W],target=left?[q,T,norm([short])]:[q,norm([short]),T];let id=enc(C);if(tried.has(id))continue;tried.add(id);attempt++;let stages=prove(t,C,target);if(stages){hit={idx,key,t0,C:enc(C),stages,target:enc(target)};found.push(hit);break}}}if(!a.some(x=>x[0]===w)){a.push([w,n]);if(a.length>80)a.shift();groups.set(g,a)}}let zz=step(t,z);if(!zz)break;z=zz}stats.push({idx,attempt,hit:!!hit})}
return {found,stats}}
const keys=[
  "1RB1RE1LC0LD1RF0LD0RE1LB1RC---1RA0RC",
  "1RB1RD1LC1RC1RF0LD0RE1LB1RC---1RA0RC",
  "1RB---1LC0LF1RF0LD0RE1LB1RC1RD1RA0RE",
  "1RB---1LC0RD1RF0LD0RE1LB1RC1RE1RA0RE",
  "1RB---1LC1LC1RF0LD0RE1LB1RC1RE1RA0RE",
  "1RB---1LC0RC1RF0LD0RE1LB1RC0LB0RA1RD",
  "1RB---1LC0RC1RF0LD0RE1LB1RC0LE0RA1RD",
  "1RB---1LC0RC1RF0LD0RE1LB1RC0RE0RA1RD",
  "1RB---1LC0RC1RF0LD0RE1LB1RC1LE0RA1RD",
  "1RB---1LC0RC1RF0LD0RE1LB1RC1RE0RA1RD"
];
const res=search(keys);
console.log(res.found.map(x=>[`${100+x.idx} ${x.key} ${x.t0} ${x.C}`,...x.stages.map(s=>s.join(" ")),`END ${x.target}`].join("\n")).join("\n\n"));
console.error(JSON.stringify(res.stats));
