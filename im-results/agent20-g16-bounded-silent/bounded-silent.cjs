"use strict";
// Bounded silent partial-map library for natural G16 carry values c.
function silentSummaryLib() {
 const min=(a,b)=>a<b?a:b;
 function bound(M){M=BigInt(M);if(M<2n)throw Error("M must be at least 2");return M}
 function atom(M,kind,c=0n){
  M=bound(M); c=BigInt(c); if(c<0n)throw Error("negative signal");
  if(kind==="quiet")return [2n,2n,1n,M-2n];
  if(kind==="add")return c<=M-2n?[2n,2n+c,1n,M-2n-c]:null;
  if(kind!=="carry")throw Error("unknown signal");
  const x=2n+((2n+c+7n)&1n),hi=min(M,2n*M-c-7n);
  return x<=hi?[x,(x+c+7n)/2n,hi-x<2n?1n:2n,(hi-x)/2n]:null;
 }
 function join(u,v){
  if(u===null||v===null)return {p:null};
  const [x,y,d,k]=u,[X,Y,D,K]=v;
  if(y+k<X||y>X+D*K)return {p:null};
  const j=y<=X?0n:(y-X+D-1n)/D,hi=min(K,(y+k-X)/D);
  if(j>hi)return {p:null};
  const i=X+D*j-y,n=hi-j;
  return {p:[x+d*i,Y+j,n===0n?1n:d*D,n],i,j,n};
 }
 function lookup(p,x){
  x=BigInt(x);if(p===null||x<p[0])return null;
  let d=x-p[0];if(d%p[2]!==0n||d/p[2]>p[3])return null;
  return p[1]+d/p[2];
 }
 function fixed(p){
  if(p===null)return null;const [x,y,d,k]=p;
  if(d===1n)return x===y?{first:x,last:x+k,stride:1n}:null;
  if(y<x||(y-x)%(d-1n)!==0n)return null;
  const i=(y-x)/(d-1n);return i<=k?{first:x+d*i,last:x+d*i,stride:1n}:null;
 }
 function literal(M,w){
  let p=atom(M,"quiet");for(const [kind,c] of w)p=join(p,atom(M,kind,c)).p;return p;
 }
 function repeat(M,p,n){
  n=BigInt(n);if(n<0n)throw Error("negative repeat");
  let a=atom(M,"quiet");
  while(n){if(n&1n)a=join(a,p).p;n>>=1n;if(n)p=join(p,p).p}return a;
 }
 return {atom,join,lookup,fixed,literal,repeat};
}
function tests(lib){
 let seed=87364121;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};let checked=0;
 function ref(M,w,x){if(x<2n||x>M)return null;for(const [kind,a] of w){if(kind==="add")x+=a;else if(kind==="carry"){let r=x+a-2n;if(r%2n===0n)return null;x=(r+9n)/2n}if(x<2n||x>M)return null}return x}
 for(let trial=0;trial<4000;trial++){const M=BigInt(2+rand(100)),n=rand(30),w=[];for(let i=0;i<n;i++)w.push([["quiet","add","carry"][rand(3)],BigInt(rand(70))]);const p=lib.literal(M,w);for(let x=2n;x<=M;x++){const a=lib.lookup(p,x),b=ref(M,w,x);if(a!==b)throw Error(`mismatch ${trial} ${x}`);checked++}const f=lib.fixed(p);for(let x=2n;x<=M;x++){let yes=f!==null&&x>=f.first&&x<=f.last&&(x-f.first)%f.stride===0n;if(yes!==(ref(M,w,x)===x))throw Error("fixed mismatch")}}
 let M=100n,p=lib.atom(M,"carry",4n);for(let i=0;i<100000;i++)p=lib.join(p,p).p;
 if(lib.lookup(p,11n)!==11n||lib.lookup(p,10n)!==null||lib.lookup(p,12n)!==null)throw Error("huge repetition");
 return {randomWords:4000,initialStateChecks:checked,repeatDoublings:100000,logicalCarries:"2^100000",summary:p.map(String),fixed:lib.fixed(p).first.toString()};
}
const lib=silentSummaryLib();
module.exports=lib;
if(require.main===module) console.log(JSON.stringify(tests(lib),null,2));
