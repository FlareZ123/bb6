"use strict";
// Exact inverse relation for nonhitting steps of the pinned G16 map.
// Digits are BigInt, rightmost first; valid stacks have length >= 2,
// ordinary digits >= 2, and positive top digit.
function valid(a){return a.length>=2&&a.every((x,i)=>typeof x==="bigint"&&x>=(i===a.length-1?1n:2n));}
function forward(a){
 if(!valid(a))throw Error("invalid stack");
 const b=a.slice();let c=4n;
 for(let i=0;i<a.length-1;i++){
  const r=b[i]+c-2n;
  if(r&1n){b[i]=(r+9n)/2n;b[i+1]+=(r+3n)/2n;return {b,hit:false,j:i};}
  b[i]=r/2n+2n;c=r/2n;
 }
 const Q=b[b.length-1]+c+2n;let w=Q,v=0;
 while(!(w&1n)){w/=2n;v++;}
 if(w===1n)return {hit:true,Q};
 b.pop();for(let j=0;j<v;j++)b.push(Q>>BigInt(j+1));
 b.push((w+5n)/2n,(w-1n)/2n);
 return {b,hit:false,Q,v};
}
function invert(b){
 if(!valid(b))throw Error("invalid stack");
 let a=[],results=[],M=b.length,p=6n;
 // All same-length predecessors, one per possible first odd cut.
 for(let i=0;i<M-1;i++){
   const even=2n*b[i]-p,odd=even-5n,next=b[i+1]-b[i]+3n;
   if(odd>=2n&&next>=(i+1===M-1?1n:2n))results.push({a:[...a,odd,next,...b.slice(i+2)],kind:"odd",j:i});
   if(even<2n)break;
   a.push(even);p=b[i];
 }
 // Every shorter predecessor must have the terminal pair (h+3,h)
 // and a maximal adjacent doubling chain ending in 2h+1. A nonmaximal
 // chain makes the previous top zero, so it is invalid.
 if(M>=3&&b[M-2]===b[M-1]+3n){
   let w=2n*b[M-1]+1n,Q=w;
   for(let v=0;v<=M-3;v++){
      if(v>0&&b[M-2-v]!==Q/2n)break;
      const n=M-v-2;
      if(a.length>=n&&Q>b[n-1])results.push({a:[...a.slice(0,n),Q-b[n-1]],kind:"top",v});
      Q*=2n;
   }
 }
 return results;
}
function weighted(a){let w=6n;for(let i=0;i<a.length;i++)w+=a[i]<<BigInt(i);return w;}
const sum=a=>a.reduce((x,y)=>x+y,0n),key=a=>a.join(",");
function test(max=10,steps=30000){
 let total=0,hit=0,nons=0,maxpre=0,topPre=0;
 function visit(a){
  total++;const f=forward(a);
  if(f.hit){hit++;return;}
  const pre=invert(f.b);maxpre=Math.max(maxpre,pre.length);
  if(pre.filter(p=>p.kind==="top").length>1)throw Error("multiple birth inverses");
  if(!pre.some(p=>key(p.a)===key(a)))throw Error("missing "+key(a)+" -> "+key(f.b));
  for(const p of pre){
   const g=forward(p.a);
   if(g.hit||key(g.b)!==key(f.b)||sum(p.a)+8n!==sum(f.b))throw Error("spurious "+key(p.a)+" -> "+key(f.b));
  }
  nons+=pre.length;
 }
 function gen(a,m){if(a.length===m){visit(a);return;}for(let x=a.length===m-1?1:2;x<=max;x++)gen([...a,BigInt(x)],m);}
 for(let m=2;m<=5;m++)gen([],m);
 // Also exhaust target stacks, not just forward images.
 let targets=0;
 function checkTarget(b){
  targets++;const pre=invert(b);
  if(pre.filter(p=>p.kind==="top").length>1)throw Error("multiple birth inverses");
  for(const p of pre){const g=forward(p.a);if(g.hit||key(g.b)!==key(b)||sum(p.a)+8n!==sum(b))throw Error("spurious target inverse");}
 }
 function gent(a,m){if(a.length===m){checkTarget(a);return;}for(let x=a.length===m-1?1:2;x<=max;x++)gent([...a,BigInt(x)],m);}
 for(let m=2;m<=5;m++)gent([],m);
 let a=[9n,10n],ambig=0,maxRootPre=0,rootHit=false,topAmbig=0,topEvents=0,falseBirth=0;
 for(let i=0;i<steps;i++){
  const f=forward(a);if(f.hit){rootHit=true;break;}
  const p=invert(f.b);
  if(!p.some(x=>key(x.a)===key(a)))throw Error("root inverse missing");
  if(p.length>1)ambig++;
  const n=p.filter(x=>x.kind==="top").length;
  if(f.Q!==undefined){topEvents++;if(n!==1)throw Error("birth inverse missing");}
  else if(n)falseBirth++;
  if(n>1)topAmbig++;
  maxRootPre=Math.max(maxRootPre,p.length);a=f.b;
 }
 return {total,hit,nons,maxpre,targets,steps,ambig,maxRootPre,rootHit,topEvents,falseBirth,topAmbig};
}
if(require.main===module)console.log(JSON.stringify(test(Number(process.argv[2]||10),Number(process.argv[3]||30000))));
module.exports={forward,invert,valid,weighted,test};
