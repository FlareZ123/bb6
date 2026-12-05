"use strict";
// Counted prefix transport through the complete 1LC B0 seam and two common
// arbitrary-one-run seams. RLE runs are BigInt; no expansion of their lengths.
const N=require("./nested-odd.js"),T=require("./credit-trace.js");
const one=g=>[[g,1n]],lead=n=>[[3,n]];
function pop(G){if(!G.length)return [undefined,[]];const [g,n]=G[0];return [g,N.join([[g,n-1n]],G.slice(1))]}
function drop20(G){let [a,H]=pop(G),[b,R]=pop(H);if(a!==2||b!==0)throw Error("bad even");return R}
function decode(tokens,p){let O=[],cost=0n;const emit=(...parts)=>{O=N.join(O,...parts)};
 function pair(b,c){if(b===1){emit(one(c+2));cost+=BigInt(c+5)}else{emit(one(2),[[0,BigInt(b-2)]],one(c));cost+=BigInt(c+9*b-4)}}
 for(const [g,count] of tokens){let n=count;if(p&&n){pair(p,g);p=0;n--}let k=n/2n;if(k){if(g===1){emit([[3,k]]);cost+=6n*k}else if(g===2){emit([[2,2n*k]]);cost+=16n*k}else throw Error("repeated run3 token")}if(n%2n)p=g}
 return {O,p,cost};
}
function transport(f,n,tokens,scan,U,gates,step,replace=false){
 const q=step(f,U),gs=T.gatesAdd(gates,T.gatesOf(q));
 if(!q.G)return {G:null,cost:q.cost+scan,gates:gs};
 const ds=[decode(tokens,0),decode(tokens,1)],ev=N.classify(q.G)==="even",i=ds.findIndex(d=>ev?d.p===0:d.p!==0),d=ds[i];if(i<0)throw Error("parity");
 let V=ev?drop20(q.G):q.G,extra=0n;
 if(!ev&&d.p!==1){if(!replace)throw Error("unrestored pending");const [a,R]=pop(V);V=N.join(one(2),[[0,BigInt(d.p-2)]],one(a-2),R);extra=9n*BigInt(d.p-1)}
 return {G:N.join(i===0?[[2,1n],[0,1n]]:[],lead(n),d.O,V),cost:q.cost+scan+6n*n+d.cost+extra+12n*BigInt(Number(i===0)-Number(ev)),gates:gs};
}
function transport123(n,U,step){
 if(n<0n)throw Error("negative lead");
 const j=U[0]?.[0]===1?U[0][1]:0n;
 let [g,W]=pop(j?U.slice(1):U),tokens,cont,delta,scan=4n*n+4n*j;
 if(g===0){let h;[h,W]=pop(W);tokens=j?[[1,2n],[2,2n],[1,j-1n],[2,1n]]:[[1,2n],[2,1n],[3,1n]];cont=h===0;delta=h===undefined?[]:one(h-1);scan+=15n;}
 else{tokens=[[1,2n],[2,2n],[1,j+1n]];cont=g===2;delta=g===undefined?[]:one(g-3);scan+=14n;}
 const gates={2:1n,3:1n};
 if(cont)return transport("1LC",n,tokens,scan,W,gates,step,true);
 const ds=[decode(tokens,0),decode(tokens,1)],i=ds.findIndex(d=>d.p!==0),d=ds[i],b=d.p;
 const last=b===1?one(2):N.join(one(2),[[0,BigInt(b-2)]],one(0));
 return {G:N.join(i===0?[[2,1n],[0,1n]]:[],lead(n),d.O,last,delta,W),cost:scan+6n*n+d.cost+(i===0?18n:6n)+BigInt(b===1?5:9*b-4),gates};
}
function common(f,kind,n,j,y,U,step){
 if(n<0n||j<0n||y<0n)throw Error("negative count");
 if(kind==="2")return transport(f,n,[[1,j+3n+2n*y]],4n*(n+j+y)+8n,U,{},step);
 if(kind==="00"&&y>=1n)return transport(f,n,[[1,j+1n],[2,1n],[1,2n*y]],4n*(n+j+y)+9n,U,{},step);
 throw Error("unsupported seam");
}
module.exports={transport123,common,decode};
