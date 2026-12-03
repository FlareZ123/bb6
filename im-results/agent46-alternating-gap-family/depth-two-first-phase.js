"use strict";
// Exact first-phase classification of E(m,x,y) for m<=87, arbitrary x,y.
// See DepthTwoFirstPhase.md for the unbounded-m reduction.
const std=require("./odd-rank.js"),ext=require("./odd-rank-extended.js"),ex=require("./inverse-exact-range.js");
const K=16, variants=[...std.variants,...ext.variants],empty={tr:[Array(K).fill(0)],acc:[false]};
function run(d,w,q=0){for(let g of w)q=d.tr[q][+g];return q}
function singleton(w){let d=ex.prefix([...w].map(Number),K);d.tr[w.length]=Array(K).fill(w.length+1);return d}
function complement(d){return {tr:d.tr,acc:d.acc.map(x=>!x)}}
function live(d){const a=d.acc.slice(),r=d.tr.map(()=>[]),q=[];for(let i=0;i<a.length;i++){if(a[i])q.push(i);for(let j of d.tr[i])r[j].push(i)}for(let i=0;i<q.length;i++)for(let j of r[q[i]])if(!a[j]){a[j]=true;q.push(j)}return a}
function nfa(){const tr=[],eps=[],acc=[];return {tr,eps,acc,state(a=false){tr.push(Array.from({length:K},()=>[]));eps.push([]);acc.push(a);return tr.length-1},edge(s,w,t){if(!w.length){eps[s].push(t);return}for(let i=0;i<w.length;i++){const g=Number(w[i]);if(!Number.isInteger(g)||g<0||g>=K)throw Error("exact alphabet not closed");const q=i===w.length-1?t:this.state();tr[s][g].push(q);s=q}}}}
function det(n,start=0){
 const tr=[],acc=[],keys=new Map(),sets=[],mark=new Uint32Array(n.tr.length);let stamp=0;
 const close=xs=>{stamp++;let q=[];for(let x of xs)if(mark[x]!==stamp){mark[x]=stamp;q.push(x)}for(let i=0;i<q.length;i++)for(let j of n.eps[q[i]])if(mark[j]!==stamp){mark[j]=stamp;q.push(j)}return q.sort((a,b)=>a-b)};
 const id=xs=>{const a=close(xs),k=a.join(",");if(!keys.has(k)){keys.set(k,sets.length);sets.push(a)}return keys.get(k)};
 id([start]);for(let i=0;i<sets.length;i++){const s=sets[i];acc.push(s.some(x=>n.acc[x]));tr.push(Array.from({length:K},(_,g)=>id(s.flatMap(x=>n.tr[x][g]))));if(sets.length>50000)throw Error("DFA limit")}
 return ex.minimize({tr,acc});
}
function language(M){
 const n=nfa(),s=n.state(),b=n.state(),c=n.state(),e=n.state(true);let a=n.state();
 n.edge(s,"20",a);for(let m=0;m<=M;m++){n.edge(a,"4",b);if(m<M){let t=n.state();n.edge(a,"3",t);a=t}}
 n.edge(b,"3",b);n.edge(b,"4",c);n.edge(c,"3",c);n.edge(c,"2",e);return det(n);
}
function haltLanguage(f){
 const extended=ext.variants.includes(f),Q=[],M=new Map(),tr=[],acc=[];
 const id=t=>{let k=JSON.stringify(t);if(!M.has(k)){M.set(k,Q.length);Q.push(t)}return M.get(k)};
 id(extended?["A",1]:0);
 for(let i=0;i<Q.length;i++){
  const t=Q[i];acc.push(t==="halt"||(extended&&ext.scan(f,t,null)===null));
  tr.push(Array.from({length:K},(_,g)=>{
   if(t==="halt")return i;
   if(extended){let z=ext.scan(f,t,g);return id(z===null?"halt":z[0])}
   if(t===3&&g===0)return id("halt");
   return id(t===0?(g===3?0:g===2?1:g===1?3:12):t===1?(g===1?1:g===0?2:g===2?0:12):t===2?(g===0?0:12):t===3?(f==="1LA"&&g===1?0:12):12);
  }));
 }return ex.minimize({tr,acc});
}
function machine(f){
 const extended=ext.variants.includes(f),T=[],TM=new Map(),edges=[];
 function tid(t){let k=JSON.stringify(t);if(!TM.has(k)){TM.set(k,T.length);T.push(t)}return TM.get(k)}
 tid(extended?[["A",1],1]:1);
 function action(t,g){
  let a;if(extended){a=ext.action(f,t,g);if(g===null)a=a.filter(([u])=>u[0][0]==="copy")}
  else if(g===null){let w=std.end(f,t);a=w===null?[]:[[12,w]]}
  else {let z=std.action(f,t,g);a=z===null?[]:[z]}
  return a.map(([u,w])=>[tid(u),w]);
 }
 return {trans(t,g){let k=g===null?K:g;edges[t]??=[];return edges[t][k]??=action(T[t],g)}};
}
function strip(w,b){let i=0;if(!b)while(w[i]===3)i++;return w.slice(i)}
function oddImage(A,D){
 if(ex.empty(D))return empty;
 const co=live(D),n=nfa(),start=n.state(),end=n.state(true),Q=[],M=new Map();
 function id(r,t,b){let k=[r,t,+b].join(",");if(!M.has(k)){M.set(k,n.state());Q.push([r,t,b])}return M.get(k)}
 n.edge(start,[],id(0,0,false));
 for(let i=0;i<Q.length;i++){
  const [r,t,b]=Q[i],s=id(r,t,b);
  if(D.acc[r])for(let [,w] of A.trans(t,null))n.edge(s,strip(w,b),end);
  for(let g=0;g<K;g++){const u=D.tr[r][g];if(!co[u])continue;
   for(let [v,w] of A.trans(t,g)){let z=strip(w,b);n.edge(s,z,id(u,v,b||z.length>0))}
  }
 }return det(n);
}
function oddPre(A,R,D){
 if(ex.empty(R)||ex.empty(D))return empty;
 const rl=live(R),dl=live(D);
 function update(q,b,w){for(let g of strip(w,b)){b=true;if(g<0||g>=K)throw Error("exact alphabet not closed");q=D.tr[q][g]}return [q,b]}
 const dN=D.tr.length,pack=(t,q,b)=>(t*dN+q)*2+Number(b),unpack=x=>[Math.floor(x/2/dN),Math.floor(x/2)%dN,!!(x%2)];
 const Q=[],M=new Map(),tr=[],acc=[];
 function id(r,S){if(!rl[r]||!S.length){r=-1;S=[]}let k=r+":"+S.join(",");if(!M.has(k)){M.set(k,Q.length);Q.push([r,S])}return M.get(k)}
 id(0,[pack(0,0,false)]);
 for(let i=0;i<Q.length;i++){
  const [r,S]=Q[i];if(r<0){acc.push(false);tr.push(Array(K).fill(i));continue}
  acc.push(R.acc[r]&&S.some(x=>{const [t,q,b]=unpack(x);return A.trans(t,null).some(([,w])=>D.acc[update(q,b,w)[0]])}));
  tr.push(Array.from({length:K},(_,g)=>{const u=R.tr[r][g];if(!rl[u])return id(-1,[]);const ns=new Set();for(let x of S){const [t,q,b]=unpack(x);for(let [v,w] of A.trans(t,g)){let [a,c]=update(q,b,w);if(dl[a])ns.add(pack(v,a,c))}}return id(u,[...ns].sort((a,b)=>a-b))}));
  if(Q.length>50000)throw Error("preimage limit");
 }
 return ex.minimize({tr,acc});
}
function classify(f,M=87){
 const initial=language(M),ray=singleton("20"),notRay=complement(ray),h=haltLanguage(f),A=machine(f),levels=[];let d=initial,maxStates=0;
 for(let i=0;!ex.empty(d)&&i<1000;i++){
  let a=ex.inter(d,notRay),r=ex.inter(d,ray);levels.push({a,r});maxStates=Math.max(maxStates,d.tr.length);
  d=oddImage(A,a);
 }
 if(!ex.empty(d))throw Error("forward not exhausted");
 let H=empty,R=empty,maxBack=0;
 for(let i=levels.length-1;i>=0;i--){
  const {a,r}=levels[i];
  H=ex.union(ex.inter(a,h),oddPre(A,a,H));
  R=ex.union(r,oddPre(A,a,R));
  maxBack=Math.max(maxBack,H.tr.length,R.tr.length);
 }
 if(!ex.empty(ex.inter(H,R)))throw Error("non-disjoint");
 return {f,H,R,rounds:levels.length,maxStates,maxBack};
}
function classifyCells(z,M=87){
 const {H,R}=z;let cells=[],maxX=0,maxY=0;
 for(let m=0;m<=M;m++){
  let h=run(H,"20"+"3".repeat(m)+"4"),r=run(R,"20"+"3".repeat(m)+"4"),sx=new Map();
  for(let x=0;;x++){
   let k=h+":"+r;if(sx.has(k)){if(sx.get(k)!==x-1)throw Error("nontrivial x period");break}sx.set(k,x);
   let a=H.tr[h][4],b=R.tr[r][4],sy=new Map(),row=[];
   const xRay=H.tr[h][3]===h&&R.tr[r][3]===r;
   for(let y=0;;y++){
    let j=a+":"+b;if(sy.has(j)){if(sy.get(j)!==y-1)throw Error("nontrivial y period");break}sy.set(j,y);
    let kind=H.acc[H.tr[a][2]]?"halt":R.acc[R.tr[b][2]]?"ray":"even";
    const yRay=H.tr[a][3]===a&&R.tr[b][3]===b;
    if(kind!=="even"){row.push([y,yRay,kind]);maxY=Math.max(maxY,y)}
    a=H.tr[a][3];b=R.tr[b][3];
   }
   if(row.length){cells.push({m,x,xRay,row});maxX=Math.max(maxX,x)}
   h=H.tr[h][3];r=R.tr[r][3];
  }
 }
 return {f:z.f,rounds:z.rounds,maxStates:z.maxStates,maxBack:z.maxBack,haltStates:H.tr.length,rayStates:R.tr.length,maxX,maxY,cells};
}
module.exports={classify,classifyCells,oddPre,oddImage,haltLanguage,language,machine};
if(require.main===module)console.log(JSON.stringify(variants.map(f=>classifyCells(classify(f))),null,2));
