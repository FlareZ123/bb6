"use strict";
// Five bounded quotient staircases; no full 2^carry-count denominator.
function staircaseLib(M) {
 M=BigInt(M);if(M<2n)throw Error("M must be at least 2");
 const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
 const floor=(x,d)=>x>=0n?x/d:-((-x+d-1n)/d),ceil=(x,d)=>-floor(-x,d);
 const mod=(a,b)=>((a%b)+b)%b;
 function domain(r){return [max(0n,ceil(2n-r,5n)),floor(M-r,5n)]}
 function make(lo,hi,r,base,last,first,step){
  if(lo>hi)return null;
  let count=last-base;
  if(count<0n)throw Error("negative staircase");
  if(count===0n){first=0n;step=1n}
  else if(count===1n)step=1n;
  if(count>0n&&(first<=lo||first+(count-1n)*step>hi))throw Error("threshold range");
  return {lo,hi,r,base,count,first,step};
 }
 function atom(kind,c=0n){
  c=BigInt(c);if(c<0n)throw Error("negative signal");
  let a=[];
  for(let i=0;i<5;i++){
   let r=BigInt(i),[lo,hi]=domain(r);
   if(kind==="quiet"||kind==="add"){
    let n=kind==="quiet"?0n:c,rr=(r+n)%5n,k=(r+n)/5n,[L,H]=domain(rr);
    lo=max(lo,L-k);hi=min(hi,H-k);
    a.push(make(lo,hi,rr,lo+k,hi+k,lo+1n,1n));
   }else if(kind==="carry"){
    let rr=3n*(r+c+2n)%5n,K=(r+c+2n-2n*rr)/5n,[L,H]=domain(rr);
    lo=max(lo,2n*L-1n-K);hi=min(hi,2n*H-K);
    let b=ceil(lo+K,2n),e=ceil(hi+K,2n);
    a.push(make(lo,hi,rr,b,e,2n*b+1n-K,2n));
   }else throw Error("unknown signal");
  }
  return a;
 }
 function value(u,q){if(u===null||q<u.lo||q>u.hi)return null;return u.base+(u.count===0n||q<u.first?0n:min(u.count,(q-u.first)/u.step+1n))}
 function lower(u,q){
  if(q<=u.base)return u.lo;
  if(q>u.base+u.count)return u.hi+1n;
  return u.first+(q-u.base-1n)*u.step;
 }
 function join(U,V){
  return U.map(u=>{
   if(u===null)return null;
   let v=V[Number(u.r)];if(v===null)return null;
   let lo=lower(u,v.lo),hi=lower(u,v.hi+1n)-1n;if(lo>hi)return null;
   let b=value(v,value(u,lo)),e=value(v,value(u,hi));
   if(b===null||e===null)throw Error("composition range");
   return make(lo,hi,v.r,b,e,b===e?0n:lower(u,lower(v,b+1n)),u.step*v.step);
  });
 }
 function lookup(U,x){x=BigInt(x);if(x<2n||x>M)return null;let u=U[Number(x%5n)],y=value(u,x/5n);return y===null?null:5n*y+u.r}
 function repeat(U,n){let a=atom("quiet");n=BigInt(n);if(n<0n)throw Error("negative repeat");while(n){if(n&1n)a=join(a,U);n>>=1n;if(n)U=join(U,U)}return a}
 function fixed(U){
  let ans=[];
  for(let i=0;i<5;i++){
   let u=U[i];if(u===null||u.r!==BigInt(i))continue;
   let a=u.lo,b=u.hi+1n;
   while(a<b){let m=(a+b)/2n;if(value(u,m)>m)a=m+1n;else b=m}
   if(a>u.hi||value(u,a)!==a)continue;
   let l=a;b=u.hi+1n;
   while(a<b){let m=(a+b)/2n;if(value(u,m)>=m)a=m+1n;else b=m}
   ans.push({first:5n*l+u.r,last:5n*(a-1n)+u.r,stride:5n});
  }
  return ans;
 }
 return {atom,join,lookup,repeat,fixed};
}
function tests(libfn){
 let seed=8735129;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};let checks=0,fixedChecks=0;
 function ref(M,w,x){for(const [kind,c] of w){if(kind==="add")x+=c;else if(kind==="carry"){let r=x+c-2n;x=r%2n===0n?r/2n+2n:(r+9n)/2n}if(x<2n||x>M)return null}return x}
 for(let trial=0;trial<6000;trial++){
  let M=BigInt(2+rand(200)),lib=libfn(M),n=rand(40),w=[],a=lib.atom("quiet");
  for(let i=0;i<n;i++){let kind=["quiet","add","carry"][rand(3)],c=BigInt(rand(130));w.push([kind,c]);a=lib.join(a,lib.atom(kind,c))}
  const f=lib.fixed(a);
  for(let x=2n;x<=M;x++){let y=ref(M,w,x);if(lib.lookup(a,x)!==y)throw Error(`state mismatch ${trial} ${x}`);checks++;let fx=f.some(p=>x>=p.first&&x<=p.last&&(x-p.first)%5n===0n);if(fx!==(y===x))throw Error("fixed mismatch");fixedChecks++}
 }
 const lib=libfn(100n);let a=lib.atom("carry",4n);for(let i=0;i<100000;i++)a=lib.join(a,a);
 let fixed=lib.fixed(a);
 let stable=[];for(let x=2n;x<=100n;x++){let y=x;for(let j=0;j<20;j++)y=ref(100n,[["carry",4n],["carry",4n],["carry",4n],["carry",4n]],y);if(lib.lookup(a,x)!==y)throw Error(`huge repeat mismatch ${x} ${y} ${lib.lookup(a,x)}`);stable.push(String(y))}
 return {randomWords:6000,checks,fixedChecks,logicalCarries:"2^100000",fixed:fixed.map(p=>Object.fromEntries(Object.entries(p).map(([k,v])=>[k,String(v)]))),summary:a.map(u=>u===null?null:Object.fromEntries(Object.entries(u).map(([k,v])=>[k,String(v)])))};
}
module.exports=staircaseLib;
if(require.main===module) console.log(JSON.stringify(tests(staircaseLib),null,2));
