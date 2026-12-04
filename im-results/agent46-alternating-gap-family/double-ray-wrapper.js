"use strict";
// Exact first-phase classification of double ray wrappers 20 3^B 20 3^L 20.
// The unbounded simultaneous depletion is reduced by the 25-return identity.
const d=require("./depth-two-first-phase.js"),ex=require("./inverse-exact-range.js");
const K=16, variants=["0RA","1RA","0RE","1LB","0RB","1LA","1LC","0LC","0LE"];
const empty={tr:[Array(K).fill(0)],acc:[false]};
function cell(b,l,star=false){
 const w=[2,0,...Array(b).fill(3),2,0,...Array(l).fill(3),2,0],D=ex.prefix(w,K);
 D.tr[w.length]=Array(K).fill(w.length+1);
 if(star)D.tr[4+b][3]=4+b;
 return D;
}
const ray=ex.prefix([2,0],K);ray.tr[2]=Array(K).fill(3);
const safe=ex.prefix([2,0,2,0],K);safe.tr[2][3]=2;safe.tr[4]=Array(K).fill(5);
const stop=ex.union(ray,safe),notStop={tr:stop.tr,acc:stop.acc.map(x=>!x)};
function classify(f){
 let init=empty;
 for(let b=0;b<9;b++)init=ex.union(init,cell(b,0,true));
 for(let b=9;b<17;b++)for(let l=0;l<2;l++)init=ex.union(init,cell(b,l));
 const A=d.machine(f),Q=d.haltLanguage(f),levels=[];
 let cur=init,max=0;
 for(let i=0;i<100&&!ex.empty(cur);i++){
  const a=ex.inter(cur,notStop),r=ex.inter(cur,ray);
  max=Math.max(max,cur.tr.length);levels.push({a,r});cur=d.oddImage(A,a);
 }
 if(!ex.empty(cur))throw Error("unexhausted");
 let H=empty,R=empty,maxBack=0;
 for(let i=levels.length-1;i>=0;i--){
  const {a,r}=levels[i];
  H=ex.union(ex.inter(a,Q),d.oddPre(A,a,H));R=ex.union(r,d.oddPre(A,a,R));
  maxBack=Math.max(maxBack,H.tr.length,R.tr.length);
 }
 if(!ex.empty(ex.inter(H,R)))throw Error("not disjoint");
 const cells=[];
 function state(D,w){return w.reduce((q,g)=>D.tr[q][g],0)}
 for(let b=0;b<17;b++){
  let h=state(H,[2,0,...Array(b).fill(3),2,0]),r=state(R,[2,0,...Array(b).fill(3),2,0]),seen=new Map();
  for(let l=0;;l++){
   if(b>=9&&l>=2)break;
   const key=h+":"+r;
   if(seen.has(key)){if(seen.get(key)!==l-1)throw Error("nontrivial unary period");break}
   seen.set(key,l);
   const ha=H.acc[H.tr[H.tr[h][2]][0]],ra=R.acc[R.tr[R.tr[r][2]][0]];
   const star=b<9&&H.tr[h][3]===h&&R.tr[r][3]===r;
   if(ha||ra)cells.push({b,l,star,kind:ha?"halt":"ray"});
   h=H.tr[h][3];r=R.tr[r][3];
  }
 }
 return {f,rounds:levels.length,max,maxBack,haltStates:H.tr.length,rayStates:R.tr.length,cells};
}
function reduce(B,L){
 B=BigInt(B);L=BigInt(L);if(B<0n||L<0n)throw Error("negative counter");
 const k=B/9n<L/2n?B/9n:L/2n;
 return [B-9n*k,L-2n*k,k];
}
module.exports={classify,reduce};
if(require.main===module)console.log(JSON.stringify(variants.map(classify),null,2));
