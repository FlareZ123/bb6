// Exact inverse of F368 capped clean blocks; independent JS port of f368_short_hazard.py.
"use strict";
function makeGrammar(){
 const memo=new Map();
 function ev(p,w){
  if(w===null)return null;
  const key=p+"|"+w;if(memo.has(key))return memo.get(key);
  let i=0,q=p,out="";
  if(p===0||p===2){let pending=p===2;while(i<w.length&&"UV".includes(w[i])){if(w[i]==="U")out+=pending?"U":"V";else if(pending){out+="UV";pending=false}else pending=true;i++}q=pending?2:0}else{while(i<w.length&&"UV".includes(w[i]))i++;out="V".repeat(i)}
  const x=w[i]||"Z",r=w.slice(i+1);let z=null;
  const pref=(a,b)=>b===null?null:a+b;
  if(q===0){if(x==="Z")z="V";else if(x==="B")z=pref("V",ev(1,r));else if(x==="C")z="U"+r;else z="C"+r}
  else if(q===2){if(x==="Z")z="UB";else if(x==="B")z=pref("UB",ev(0,r));else if(x==="b")z=pref("Ub",ev(0,r));else {const g=ev(0,ev(1,r));if(g!==null){const t=g.replace(/^U*/,""),n=g.length-t.length;const k={V:[1,"B"],B:[2,"b"],b:[1,"V"]}[t[0]];if(!k)throw Error("bad add4");z="U".repeat(n+k[0])+k[1]+t.slice(1)}}}
  else if(q===1){if(x==="Z")z="V";else if(x==="B")z="VC"+r;else if(x==="C")z=ev(3,r);else z=ev(2,r)}
  else {if(x==="Z")z="VVC";else if(x==="B")z=pref("V",ev(1,ev(2,r)));else if(x==="b")z=pref("V",ev(1,ev(1,r)))}
  const ans=pref(out,z);memo.set(key,ans);return ans
 }
 return ev
}
function split(w){if(w===null)throw Error("failure");const s=w.replace(/^[UV]*/,"");return [w.slice(0,w.length-s.length),s]}
function bits(v){return v?BigInt("0b"+v.replaceAll("U","0").replaceAll("V","1")):0n}
function mask(n){return (1n<<BigInt(n))-1n}
function mulX(p,r){for(let a=1;r;a*=2,r=Math.floor(r/2))if(r%2)p^=p<<BigInt(a);return p}
function divX(p,r){for(let a=1;r;a*=2,r=Math.floor(r/2))if(r%2){let q=p>>BigInt(a);for(let b=a;b<p.toString(2).length;b*=2)q^=q>>BigInt(b);if((q^(q<<BigInt(a)))!==p)throw Error("nonexact division");p=q}return p}
function rank(p,s){if(p<=0n)throw Error("bad code");let d=BigInt(p.toString(2).length-1);let z=0n;while(((p>>z)&1n)===0n)z++;return d*(d+1n)+z+(d+1n)*BigInt(!s.startsWith("b"))}
function graph(cap=302){
 const ev=makeGrammar(),S=new Set([""]),todo=[""],incoming=new Map(),outgoing=new Map();let edges=0;
 for(let i=0;i<todo.length;i++){const s=todo[i];let w=s,M=0;const row=[];outgoing.set(s,row);for(let r=0;r<=cap;r++){
  const [v,t]=split(ev(0,w));if(!S.has(t)){S.add(t);todo.push(t)}
  const m=v.length,e=M+1+m,V=bits(v),L=(mask(M+1)<<BigInt(m))|V;
  const a={s,t,r,M,m,e,V,L};row.push(a);
  if(!incoming.has(t))incoming.set(t,[]);incoming.get(t).push(a);edges++;
  if(r<cap){let [u,t2]=split(ev(2,w));if(u.includes("V"))throw Error("nonzero pending output");M+=u.length;w=t2}
 }}
 return {roster:[...S].sort(),incoming,outgoing,edges}
}
function backward(q,a){if((q&mask(a.e))!==a.L)return null;const h=q>>BigInt(a.e);return mulX(1n^h^(h<<1n),a.r)}
function forward(p,a){const u=divX(p,a.r),v=divX((u<<BigInt(a.M+1))^1n,1);return (v<<BigInt(a.m))^a.V}
function preimages(q,t,g){return (g.incoming.get(t)||[]).flatMap(a=>{const p=backward(q,a);if(p===null)return [];if(rank(p,a.s)>=rank(q,t))throw Error("nondecreasing inverse rank");return [{p,s:a.s,r:a.r}]})}
function fanin(row){const counts=new Map();for(const a of row){const key=a.L.toString(2).padStart(a.e,"0").split("").reverse().join("");counts.set(key,(counts.get(key)||0)+1)}let max=0;for(const [key,n] of counts){let sum=n;for(let i=1;i<key.length;i++)sum+=counts.get(key.slice(0,i))||0;max=Math.max(max,sum)}return {edges:row.length,labels:counts.size,max}}
function invXmod(p,r,n){p&=mask(n);for(let a=1;r;a*=2,r=Math.floor(r/2))if(r%2)for(let b=a;b<n;b*=2)p=(p^(p<<BigInt(b)))&mask(n);return p}
function composeImage(path){let E=0,L=0n;for(const a of path){const h=invXmod(L^mulX(1n,a.r),a.r+1,E);L=a.L|(h<<BigInt(a.e));E+=a.e}return {E,L}}
function parity(p){let b=0;while(p){p&=p-1n;b^=1}return b}
function hazardChain(g,i,k){let t=g.roster[i],rev=[],seen=new Set();while((g.incoming.get(t)||[]).length===1&&!seen.has(t)){seen.add(t);const a=g.incoming.get(t)[0];rev.push(a);t=a.s}const path=rev.reverse(),{E,L}=composeImage(path),h=invXmod(L,k,E),hmin=parity(h)?h:h^(1n<<BigInt(E)),q=mulX(hmin,k);let p=q;for(const a of [...path].reverse()){p=backward(p,a);if(p===null)throw Error("bad composite inverse")}let round=p;for(const a of path)round=forward(round,a);if(round!==q||parity(divX(q,k))!==1)throw Error("bad composite witness");return {target:i,k,chain:path.map(a=>({source:g.roster.indexOf(a.s),target:g.roster.indexOf(a.t),r:a.r,M:a.M,m:a.m,e:a.e})),E,L:L.toString(16),minimumTargetDegree:q.toString(2).length-1,minimumSourceDegree:p.toString(2).length-1}}
function reverseReachable(q,t,g){if(q<=0n)throw Error("nonpositive code");const stack=[{p:q,s:t}],seen=new Set();while(stack.length){const a=stack.pop();if(a.p===1n&&a.s==="")return true;const key=a.p.toString(16)+"|"+a.s;if(seen.has(key))continue;seen.add(key);for(const b of preimages(a.p,a.s,g))stack.push(b)}return false}
function audit(){
 const g=graph(),stats=g.roster.map(t=>fanin(g.incoming.get(t)||[]));let count=0;for(const row of g.outgoing.values())for(const a of row){for(const h of [0n,BigInt(1+(a.r*17+a.m*31)%257)]){const q=a.L|(h<<BigInt(a.e)),p=backward(q,a);if(forward(p,a)!==q||rank(p,a.s)>=rank(q,a.t))throw Error("inverse check");count++}}
 const hazards=[41,75,83,142,209,217,218,256,260,274,298,343,390].map(i=>({i,...stats[i]}));
 let root=1n,s="",steps=0,max=0;
 for(let i=0;i<64;i++){let u=root,r=0;while(true){try{u=divX(u,1);r++}catch{break}}if(r>302)throw Error("unexpected long run");const a=g.outgoing.get(s)[r],q=forward(root,a);const ps=preimages(q,a.t,g);if(!ps.some(p=>p.p===root&&p.s===s&&p.r===r))throw Error("root reverse lost");max=Math.max(max,ps.length);root=q;s=a.t;steps+=r+1}
 return {states:g.roster.length,edges:g.edges,labels:stats.reduce((a,b)=>a+b.labels,0),maxFanin:Math.max(...stats.map(x=>x.max)),uniqueTargets:stats.filter(x=>x.max===1).length,smallTargets:stats.filter(x=>x.max<=15).length,checks:count,rootRoundtrip:{blocks:64,sections:steps,maxFanin:max},hazards,chains:[hazardChain(g,218,307),hazardChain(g,256,307)]}
}
if(require.main===module) console.log(JSON.stringify(audit(),null,2));
module.exports={graph,backward,forward,preimages,composeImage,reverseReachable,audit};
