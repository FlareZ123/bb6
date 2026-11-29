'use strict';
// Equal heads and equal exterior; paired words may differ inside a moving window.
function defectSearch(index,pairs,lo=0,hi=Infinity,radius=2,limit=16,defect=1,cap=16){
 function parse(s,f=0){return s.replace(/_/g,"").match(/.{3}/g).map(x=>x==="---"?-1:+x[0]*12+((+(x[1]==="R")^f)*6)+x.charCodeAt(2)-65)}
 function delay(t){let d=0;for(let q=0;q<6;q++){let p=q,n=0,seen=0;while(p!==0&&!(seen>>p&1)&&t[2*p]>=0&&t[2*p]<12){seen|=1<<p;p=t[2*p]%6;n++}if(p===0)d=Math.max(d,n)}return d}
 function trace(t,q,m,r,k){const W=2*r+1;let h=r,L=[],halt=0;for(let i=1;i<=k;i++){if(h<0||h>=W)break;const e=t[2*q+(m>>h&1)];if(e<0){halt=i;break}m=e>=12?m|1<<h:m&~(1<<h);h+=e%12>=6?1:-1;q=e%6;L.push([m,h,q,i])}return [L,halt]}

 function step(t,q,l,r){const e=t[2*q+Number(r&1n)];if(e<0)return null;const w=BigInt(Math.floor(e/12));return e%12>=6?[e%6,(l<<1n)|w,r>>1n]:[e%6,l>>1n,((r>>1n)<<2n)|(w<<1n)|(l&1n)]}
 function mask(l,z,r){let w=0;for(let i=0;i<r;i++)w|=Number(l>>BigInt(r-1-i)&1n)<<i;return w|(Number(z&((1n<<BigInt(r+1))-1n))<<r)}

 function assert(b){if(!b)throw Error("certificate check failed")}
 function replay(t,q,initial,r,n){let w=Array.from({length:2*r+1},(_,i)=>initial>>i&1),h=r;for(let j=1;j<=n;j++){assert(h>=0&&h<w.length);let e=t[2*q+w[h]];if(e<0){assert(j===n);return null}w[h]=+(e>=12);h+=e%12>=6?1:-1;q=e%6}return {w,h,q}}
 function verifyRoot(t,n,r){let s=new Set(),q=0,h=0;for(let i=0;i<n;i++){let e=t[2*q+ +s.has(h)];assert(e>=0);if(e>=12)s.add(h);else s.delete(h);h+=e%12>=6?1:-1;q=e%6}let tape=[...s].map(p=>p-h).sort((a,b)=>a-b);let m=0;for(let p of tape)if(p>=-r&&p<=r)m|=1<<(p+r);return {q,tape,m}}

 function pop(x){let k=0;while(x){x&=x-1;k++}return k}
 function guard(t,u,r,k){
  const W=2*r+1,N=1<<W,S=36*N*N,full=N-1,id=(q,p,m,z)=>((6*q+p)*N+m)*N+z;
  const options=new Map(),P=new Int16Array(S),INF=cap+1;P.fill(INF);
  const A=Array.from({length:N},(_,w)=>Array.from({length:6},(_,q)=>trace(t,q,w,r,k))),B=Array.from({length:N},(_,w)=>Array.from({length:6},(_,q)=>trace(u,q,w,r,k)));
  for(let m=0;m<N;m++)for(let z=0;z<N;z++)if(pop(m^z)<=defect)for(let q=0;q<6;q++)for(let p=0;p<6;p++){
   const [a,ah]=A[m][q],[b,bh]=B[z][p],os=[];
   if(ah&&bh)os.push([ah,bh,[]]);
   for(const x of a)for(const y of b)if(x[1]===y[1]){
    const d=x[1]-r;let a0,b0,ns;
    if(d>=0){let drop=(1<<d)-1;if(((x[0]^y[0])&drop)!==0)continue;a0=x[0]>>d;b0=y[0]>>d;ns=Array.from({length:1<<d},(_,i)=>i<<(W-d))}
    else {let drop=full^((1<<(W+d))-1);if(((x[0]^y[0])&drop)!==0)continue;a0=(x[0]<<(-d))&full;b0=(y[0]<<(-d))&full;ns=Array.from({length:1<<(-d)},(_,i)=>i)}
    if(pop(a0^b0)>defect)continue;
    os.push([x[3],y[3],ns.map(f=>id(x[2],y[2],a0|f,b0|f))]);
   }
   if(os.length){const j=id(q,p,m,z);options.set(j,os);P[j]=0}
  }
  const value=o=>{let m=0;for(const j of o[2]){if(P[j]===INF)return INF;m=Math.max(m,P[j])}return Math.min(INF,Math.max(0,o[0]-o[1]+m))};
  let change=true;while(change){change=false;for(const [j,os] of options)if(P[j]<INF){let v=INF;for(const o of os){v=Math.min(v,value(o));if(v===P[j])break}if(v>P[j]){P[j]=v;change=true}}}
  return {N,r,P,id,options,value,INF};
 }
 function root(t,u,g,margin){
  let seen=new Map(),q=0,l=0n,z=0n;
  const exterior=(l,z)=> (l>>BigInt(g.r)).toString(16)+","+(z>>BigInt(g.r+1)).toString(16);
  for(let i=0;i<=1500;i++){let key=exterior(l,z),v=seen.get(key)||new Map(),m=mask(l,z,g.r),qm=q*g.N+m;if(!v.has(qm))v.set(qm,i);seen.set(key,v);let x=step(t,q,l,z);if(!x)break;[q,l,z]=x}
  q=0;l=0n;z=0n;
  for(let j=0;j<=1500;j++){let v=seen.get(exterior(l,z)),m=mask(l,z,g.r);if(v)for(const [pm,i] of v){let p=Math.floor(pm/g.N),w=pm%g.N,k=g.id(p,q,w,m);if(g.P[k]<g.INF&&i+g.P[k]<=j+margin)return [i,j,p,q,w,m]}let x=step(u,q,l,z);if(!x)break;[q,l,z]=x}return null;
 }
 function cert(t,u,g,R){
  const [a,b,q,p,m,z]=R,rx=verifyRoot(t,a,g.r),ry=verifyRoot(u,b,g.r),ext=x=>x.tape.filter(i=>Math.abs(i)>g.r);
  assert(rx.q===q&&ry.q===p&&rx.m===m&&ry.m===z&&JSON.stringify(ext(rx))===JSON.stringify(ext(ry)));
  const k=g.id(q,p,m,z);assert(a+delay(t)+g.P[k]<=b+delay(u));let todo=[k],seen=new Set(todo),rules=[];
  for(let i=0;i<todo.length;i++){
   const j=todo[i],w=Math.floor(j/g.N)%g.N,v=j%g.N,pair=Math.floor(j/(g.N*g.N));
   assert(pop(w^v)<=defect);
   const o=g.options.get(j).filter(z=>g.value(z)<=g.P[j]).sort((a,b)=>a[0]+a[1]-b[0]-b[1]||a[2].length-b[2].length)[0];assert(o&&o[0]>0&&o[1]>0);
   const A=replay(t,Math.floor(pair/6),w,g.r,o[0]),B=replay(u,pair%6,v,g.r,o[1]);
   if(!A||!B)assert(A===null&&B===null&&o[2].length===0&&o[0]<=o[1]+g.P[j]);
   else{
    assert(A.h===B.h);const W=A.w.length,d=A.h-g.r;
    for(let old=0;old<W;old++)if(old-d<0||old-d>=W)assert(A.w[old]===B.w[old]);
    const next=[];
    for(let n=0;n<g.N;n++){let ok=true,z=0;for(let x=0;x<W;x++){let old=x+d,bit=n>>x&1;if(old>=0&&old<W){if(bit!==A.w[old]){ok=false;break}z|=B.w[old]<<x}else z|=bit<<x}if(ok)next.push(g.id(A.q,B.q,n,z))}
    assert(JSON.stringify(next.sort((a,b)=>a-b))===JSON.stringify(o[2].slice().sort((a,b)=>a-b)));
    for(const k of next){assert(g.P[k]<g.INF&&o[0]+g.P[k]<=o[1]+g.P[j]);if(!seen.has(k)){seen.add(k);todo.push(k)}}
   }
   rules.push([j,o[0],o[1],g.P[j]]);
  }return rules;
 }
 let hits=[],count=0;for(const [a,b,orientation] of pairs.slice(lo,hi))for(const f of (orientation===undefined?[0,1]:[orientation])){
  const t=parse(a.table),u=parse(b.table,f),g=guard(t,u,radius,limit);count++;
  const R=root(t,u,g,delay(u)-delay(t));if(R){const rules=cert(t,u,g,R);hits.push({group:a.group,toGroup:b.group,from:a.local_index,to:b.local_index,first:a.table,second:b.table,flip:f,root:R,rules});break}
 }
 return {range:[lo,Math.min(hi,pairs.length)],pairs:pairs.length,count,radius,limit,defect,cap,hits};
}
module.exports={defectSearch};
if(require.main===module){const fs=require("node:fs"),p=__dirname+"/";const index=JSON.parse(fs.readFileSync(p+"macro-source-scc-index.json"));const map=new Map(index.nodes.map(x=>[x.group+":"+x.local_index,x]));const pairs=JSON.parse(fs.readFileSync(p+"cross-candidates.json")).candidates.flatMap(([a,i,b,j,f])=>[[map.get(a+":"+i),map.get(b+":"+j),f],[map.get(b+":"+j),map.get(a+":"+i),f]]);const result=defectSearch(index,pairs,+process.argv[2]||0,+(process.argv[3]||pairs.length),+(process.argv[5]||2),+(process.argv[6]||16),+(process.argv[7]||1),+(process.argv[8]||16));fs.writeFileSync(process.argv[4]||"defect-witnesses.json",JSON.stringify(result)+"\n");console.log({range:result.range,count:result.count,hits:result.hits.length})}
