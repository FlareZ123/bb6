#!/usr/bin/env node
// Discovery only. The independent finite checker and Lean proof do not use this script.
(function discover(){
"use strict";
const fs=require("fs"),path=require("path");
const {obs,G,run,options}=require("./discover-moving-crossing.js");
const pad=options.padding;
let w=obs.seed,W=[];for(let i=0;i<300;i++){W.push(w);w=run(w);if(!w)throw Error("orbit")}
let gaps=w=>w.split("1").slice(1,-1).map(x=>x.length).join("");
let enc=g=>[...g].map(x=>"0".repeat(+x)+"1").join("");
function split(w){let r=gaps(w).slice(3),p=0;while(r.startsWith("121112")){p++;r=r.slice(6)}return [p,r]}
function fit(i){let [p0,r0]=split(W[i]),[p1,r1]=split(W[i+18]);let d=r1.length-r0.length;if(d!==33||p1!==p0+6)return null;for(let j=0;j<=r0.length;j++){let mid=r1.slice(j,j+d);let ok=true;for(let k=1;i+18*k<W.length;k++){let [p,r]=split(W[i+18*k]);if(p!==p0+6*k||r!==r0.slice(0,j)+mid.repeat(k)+r0.slice(j)){ok=false;break}}if(ok)return ["1"+enc("112"+"121112".repeat(p0)),enc("121112".repeat(6)),enc(r0.slice(0,j)),enc(mid),enc(r0.slice(j))]}return null}
let n0=48,phase=Array.from({length:18},(_,i)=>fit(n0+i));
function word(p,k){return p[0]+p[1].repeat(k)+p[2]+p[3].repeat(k)+p[4]}
function pathBetween(w,z){if(!z.startsWith("101")||z.length>w.length+pad+3)throw Error("bad target");let x=w+"0".repeat(pad),y=z.slice(3).padEnd(x.length,"0");let paths=new Map([[obs.start,[obs.start]]]);for(let i=0;i<x.length;i++){let next=new Map();for(let [u,p] of paths)for(let [v,b] of G[u][+x[i]])if(b===+y[i]&&!next.has(v))next.set(v,[...p,v]);paths=next;if(!paths.size)return null}return {x,y,path:paths.get(0)}}
function cut(x,a,len){return x.slice(0,a)+x.slice(a+len)}
function bridge(A,B){let base=A[0]+A[2]+A[4];if(base!==B[0]+B[2]+B[4])return null;let a=A[0].length,b=a+A[2].length,c=B[0].length,d=c+B[2].length;let l=Math.min(a,c),h=Math.max(a,c),m=Math.min(b,d),n=Math.max(b,d);if(h>m)return null;let x=base.slice(l,h),y=base.slice(m,n),u=a<=c?A[1]:B[1],up=a<=c?B[1]:A[1],v=b<=d?A[3]:B[3],vp=b<=d?B[3]:A[3];if(u+x!==x+up||v+y!==y+vp)return null;return {p:base.slice(0,l),x,m:base.slice(h,m),y,s:base.slice(n),u,up,v,vp,d:a<=c,e:b<=d}}
const prefix=[];for(let i=0;i<n0;i++){let z=pathBetween(W[i],W[i+1]);if(!z?.path)throw Error("prefix "+i);prefix.push(z)}
const transitions=[];for(let i=0;i<18;i++){let p=phase[i],q=phase[(i+1)%18],inc=i===17?1:0;
let w=word(p,1),z=word(q,1+inc),v=pathBetween(w,z);if(!v?.path)throw Error("phase path "+i);
let x0=word(p,0)+"0".repeat(pad),y0=word(q,inc).slice(3).padEnd(x0.length,"0");
let X=p[1].length,Y=p[3].length,first=[],second=[];
for(let j=Math.max(0,p[0].length-100);j<=p[0].length&&j+X<=v.x.length;j++)if(v.path[j]===v.path[j+X])first.push(j);
let lo=p[0].length+X+p[2].length;for(let j=Math.max(0,lo-100);j<=lo+50&&j+Y<=v.x.length;j++)if(v.path[j]===v.path[j+Y])second.push(j);
let found=null;for(let a of first){for(let b of second){if(a+X>b)continue;if(cut(cut(v.x,b,Y),a,X)!==x0||cut(cut(v.y,b,Y),a,X)!==y0)continue;
let cuts=[0,a,a+X,b,b+Y,v.x.length],parts=cuts.slice(1).map((end,j)=>({x:v.x.slice(cuts[j],end),y:v.y.slice(cuts[j],end),path:v.path.slice(cuts[j],end+1)}));
let xs=parts.map(t=>t.x),ys=parts.map(t=>t.y);ys[0]="101"+ys[0];
let cx=[...p];cx[4]+="0".repeat(pad);
let opad=x0.length+3-word(q,inc).length,cy=[...q];if(inc){cy[0]+=cy[1];cy[2]+=cy[3]}cy[4]+="0".repeat(opad);
let bx=bridge(xs,cx),by=bridge(ys,cy);if(!bx||!by)continue;found={parts,xs,ys,cx,cy,bx,by,opad,inc};break}if(found)break}
if(!found)throw Error("no compatible pumping bridge "+i);transitions.push(found)}
const data={histories:obs.S,start:obs.start,seed:obs.seed,words:W.slice(0,n0+1),phase,prefix,transitions,pad};
const {check}=require("./verify-moving-pump.js");
console.log("PASS",check(data));fs.mkdirSync(options.output,{recursive:true});
fs.writeFileSync(path.join(options.output,"code22-moving-pump-certificate.json"),JSON.stringify(data));
})();
