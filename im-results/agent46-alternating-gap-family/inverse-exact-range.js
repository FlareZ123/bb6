"use strict";
// Exact bounded inverse for the four standard variants preserving gaps 0..4.
// Finite forward ancestry filters are sound for every root-reachable word.
const std=require("./odd-rank.js"),ext=require("./odd-rank-extended.js");
const K=5,variants=["0RE","0RA","1RA","1LA"];
function prefix(w,K=5){
 const n=w.length,tr=[];
 for(let i=0;i<n;i++)tr.push(Array.from({length:K},(_,g)=>g===w[i]?i+1:n+1));
 tr.push(Array(K).fill(n),Array(K).fill(n+1));
 return {tr,acc:Array.from({length:n+2},(_,i)=>i===n)};
}
const EMPTY={tr:[Array(K).fill(0)],acc:[false]},EVEN=prefix([2,0]),ODD=prefix([3]);
const empty=D=>!D.acc.some(Boolean);
function run(D,w,q=0){for(let g of w)q=D.tr[q][g];return q}
const accepts=(D,w)=>D.acc[run(D,w)];
function minimize(D){
 const {tr,acc}=D,K=tr[0].length,n=tr.length,cls=new Int32Array(n),pos=new Int32Array(n),yes=[],no=[];
 for(let i=0;i<n;i++){const a=acc[i]?yes:no;pos[i]=a.length;a.push(i)}
 if(!yes.length||!no.length)return {tr:[Array(K).fill(0)],acc:[!!yes.length]};
 const blocks=[no,yes];for(let i of yes)cls[i]=1;
 const head=Array.from({length:K},()=>new Int32Array(n).fill(-1)),next=Array.from({length:K},()=>new Int32Array(n));
 for(let g=0;g<K;g++)for(let i=0;i<n;i++){const j=tr[i][g];next[g][i]=head[g][j];head[g][j]=i;}
 const work=[],queued=new Uint8Array(n),push=b=>{if(!queued[b]){queued[b]=1;work.push(b)}};
 push(no.length<=yes.length?0:1);
 const hits=Array(n);
 for(let h=0;h<work.length;h++){
  const a=work[h],splitter=blocks[a].slice();queued[a]=0;
  for(let g=0;g<K;g++){
   const touched=[];
   for(let j of splitter)for(let i=head[g][j];i>=0;i=next[g][i]){
    const b=cls[i];if(!hits[b]){hits[b]=[];touched.push(b)}hits[b].push(i);
   }
   for(let b of touched){
    const hit=hits[b];hits[b]=undefined;const old=blocks[b];if(hit.length===old.length)continue;
    const z=blocks.length,v=[];blocks.push(v);
    for(let i of hit){const k=pos[i],last=old.pop();if(k<old.length){old[k]=last;pos[last]=k;}cls[i]=z;pos[i]=v.length;v.push(i);}
    if(queued[b])push(z);else push(old.length<=v.length?b:z);
   }
  }
 }
 const ids=new Map(),q=[],ts=[],as=[],id=b=>{if(!ids.has(b)){ids.set(b,q.length);q.push(b)}return ids.get(b)};
 id(cls[0]);for(let i=0;i<q.length;i++){const rep=blocks[q[i]][0];as.push(!!acc[rep]);ts.push(tr[rep].map(j=>id(cls[j])));}
 return {tr:ts,acc:as};
}
function prod(A,B,op){
 const K=A.tr[0].length,n=B.tr.length,Q=[0],M=new Map([[0,0]]),tr=[],acc=[];
 const id=x=>{if(!M.has(x)){M.set(x,Q.length);Q.push(x)}return M.get(x)};
 for(let i=0;i<Q.length;i++){
  const a=Math.floor(Q[i]/n),b=Q[i]%n;
  acc.push(op(A.acc[a],B.acc[b]));
  tr.push(Array.from({length:K},(_,g)=>id(A.tr[a][g]*n+B.tr[b][g])));
 }
 return minimize({tr,acc});
}
const inter=(A,B)=>prod(A,B,(a,b)=>a&&b),union=(A,B)=>prod(A,B,(a,b)=>a||b);
function boundM(D){
 const {tr,acc}=D,R=tr.map(()=>[]),co=acc.slice(),Q=[];
 for(let i=0;i<tr.length;i++){if(co[i])Q.push(i);for(let j of tr[i])R[j].push(i)}
 for(let j=0;j<Q.length;j++)for(let i of R[Q[j]])if(!co[i]){co[i]=true;Q.push(i)}
 let q=run(D,[2,0]),seen=new Set(),m=0,mx=-1;
 while(!seen.has(q)&&co[q]){
  if(acc[q]||tr[q].some((j,g)=>g!==3&&co[j]))mx=m;
  seen.add(q);q=tr[q][3];m++;
 }
 return seen.has(q)?null:mx;
}
function build(f){
 if(!variants.includes(f))throw Error("variant does not have verified exact alphabet closure");
 const extended=ext.variants.includes(f),Q=[],M=new Map(),T=[],E=[];
 const id=s=>{let k=JSON.stringify(s);if(!M.has(k)){M.set(k,Q.length);Q.push(s)}return M.get(k)};
 const init=[id(extended?[["A",1],0]:0),id(extended?[["A",1],1]:1)];
 function action(s,g){
  if(extended)return ext.action(f,s,g);
  if(g===null){let w=std.end(f,s);return w===null?[]:[[12,w]]}
  let z=std.action(f,s,g);return z===null?[]:[z];
 }
 const good=s=>extended?s[0][0]==="copy":s===12;
 const clamp=w=>{if(w.some(g=>g>=K||g<0))throw Error("overflow");return w};
 for(let i=0;i<Q.length;i++){
  const s=Q[i];E.push(action(s,null).filter(([u])=>good(u)).map(([,w])=>clamp(w)));
  T.push(Array.from({length:K},(_,g)=>{
   const a=[],seen=new Set();
   for(let x=g;x<=g;x++)for(let [u,w0] of action(s,x)){
    const j=id(u),w=clamp(w0),k=j+":"+w.join("");
    if(!seen.has(k)){seen.add(k);a.push([j,w])}
   }
   return a;
  }));
 }
 return {init,T,E};
}
function coaccessible(D){
 const n=D.tr.length,live=D.acc.slice(),rev=D.tr.map(()=>[]),qq=[];for(let i=0;i<n;i++){if(live[i])qq.push(i);for(let j of D.tr[i])rev[j].push(i)}for(let i=0;i<qq.length;i++)for(let j of rev[qq[i]])if(!live[j]){live[j]=true;qq.push(j)}
 return live;
}
function pre(A,D,odd,R,limit=2000000){
 const n=D.tr.length,start=A.init[+odd]*n+run(D,odd?[]:[2,0]),Q=[],M=new Map(),tr=[],acc=[];
 const live=coaccessible(D),rl=coaccessible(R),rn=R.tr.length;
 const id=(x,b)=>{if(x<0||!live[x%n]||!rl[b]){x=-1;b=0;}const k=x*rn+b;if(!Number.isSafeInteger(k))throw Error("product overflow");if(!M.has(k)){M.set(k,Q.length);Q.push([x,b])}return M.get(k)};
 id(start,0);
 for(let i=0;i<Q.length;i++){
  const [x,b]=Q[i],t=Math.floor(x/n),a=x%n;
  if(x<0){acc.push(false);tr.push(Array(K).fill(i));continue}
  acc.push(R.acc[b]&&A.E[t].some(w=>D.acc[run(D,w,a)]));
  const row=[];for(let g=0;g<K;g++){const z=A.T[t][g];if(z.length>1)throw Error("nondeterministic");row.push(id(z.length?z[0][0]*n+run(D,z[0][1],a):-1,R.tr[b][g]))}tr.push(row);
  if(Q.length>limit)throw Error("preimage state limit");
 }
 return minimize({tr,acc});
}
function singleton(w,K=5){const D=prefix(w,K),n=w.length;D.tr[n]=Array(K).fill(n+1);return D;}
function image(A,D,limit=200000){
 const K=D.tr[0].length,n=D.tr.length,co=coaccessible(D),tr=[],eps=[],acc=[];
 const state=a=>{tr.push(Array.from({length:K},()=>[]));eps.push([]);acc.push(!!a);return tr.length-1};
 const start=state(false),end=state(true),Q=[],M=new Map();
 function edge(s,w,t){if(!w.length){eps[s].push(t);return;}for(let i=0;i<w.length;i++){let q=i===w.length-1?t:state(false);tr[s][w[i]].push(q);s=q;}}
 function id(a,t){const k=a*A.T.length+t;if(!M.has(k)){M.set(k,state(false));Q.push([a,t])}return M.get(k)}
 edge(start,[2,0],id(0,A.init[0]));edge(start,[],id(0,A.init[1]));
 for(let i=0;i<Q.length;i++){const [a,t]=Q[i],s=id(a,t);if(D.acc[a])for(const w of A.E[t])edge(s,w,end);
  for(let g=0;g<K;g++){const b=D.tr[a][g];if(!co[b])continue;for(let [u,w] of A.T[t][g])edge(s,w,id(b,u));}
 }
 const rev=tr.map(()=>[]),live=acc.slice(),q=[end];for(let i=0;i<tr.length;i++){for(let j of eps[i])rev[j].push(i);for(let xs of tr[i])for(let j of xs)rev[j].push(i);}for(let i=0;i<q.length;i++)for(let j of rev[q[i]])if(!live[j]){live[j]=true;q.push(j)}
 const seen=new Map(),sets=[],dt=[],da=[];
 const mark=new Uint32Array(tr.length);let stamp=0;
 function close(xs){stamp++;const q=[];for(let x of xs)if(live[x]&&mark[x]!==stamp){mark[x]=stamp;q.push(x)}for(let i=0;i<q.length;i++)for(let j of eps[q[i]])if(live[j]&&mark[j]!==stamp){mark[j]=stamp;q.push(j)}return q.sort((a,b)=>a-b)}
 function sid(xs){const z=close(xs),k=z.join(",");if(!seen.has(k)){seen.set(k,sets.length);sets.push(z)}return seen.get(k)}
 sid([start]);for(let i=0;i<sets.length;i++){const z=sets[i];da.push(z.some(j=>acc[j]));dt.push(Array.from({length:K},(_,g)=>sid(z.flatMap(j=>tr[j][g]))));if(sets.length>limit)throw Error("image limit");}
 return minimize({tr:dt,acc:da});
}
function range(A,k){const K=A.T[0].length;let R=union(prefix([2,0],K),prefix([3],K));for(let i=0;i<k;i++)R=inter(R,union(singleton([2,0,2],K),image(A,R)));return R;}
function previousEven(A,D,R){
 const m=boundM(D);if(m===null)throw Error("unbounded first counter");
 if(m<0)return EMPTY;
 let P=pre(A,D,false,R),U=EMPTY;
 for(let j=0;j<=m;j++){
  U=union(U,inter(P,EVEN));
  P=inter(P,ODD);
  if(empty(P))return U;
  if(j<m)P=pre(A,P,true,R);
 }
 return U;
}
const cleanPrefix=(m,x)=>[2,0,...Array(m).fill(3),4,...Array(x).fill(3),4];
function certify(f,m=12,x=2,maxDepth=8,rangeDepth=6){
 return certifyPrefix(f,cleanPrefix(m,x),maxDepth,rangeDepth);}
function certifyPrefix(f,p,maxDepth=8,rangeDepth=6){
 const A=build(f),R=range(A,rangeDepth);let D=inter(prefix(p),R),log=[];
 for(let i=0;i<=maxDepth;i++){
  const root=accepts(D,[2,0,2]),b=boundM(D);
  log.push({depth:i,states:D.tr.length,maxCounter:b,root});
  if(root)return {variant:f,prefix:p,rangeDepth,ok:false,reason:"root in overapproximation",log};
  if(empty(D))return {variant:f,prefix:p,rangeDepth,ok:true,log};
  if(b===null||i===maxDepth)return {variant:f,prefix:p,rangeDepth,ok:false,reason:"unbounded or depth limit",log};
  D=previousEven(A,D,R);
 }
 throw Error("unreachable");
}
if(require.main===module){
 let f=process.argv[2],m=Number(process.argv[3]??12),x=Number(process.argv[4]??2);
 console.log(JSON.stringify((f?[f]:variants).map(v=>certify(v,m,x,8,Number(process.argv[5]??6))),null,2));
}
module.exports={variants,prefix,empty,accepts,minimize,inter,union,boundM,build,pre,previousEven,certify,certifyPrefix,range,image};
