'use strict';
// Exact affine-cylinder batch search for the accepted F321 virtual inverse window.
// See README.md for correctness and integer-range proof. No astronomical counters.
function batch(K,s=0){
  if(!Number.isSafeInteger(K)||K<0||K>2**40||
     !Number.isSafeInteger(s)||s<0||s>4793482||s%3)
    throw Error("domain: 0<=K<=2^40, 0<=s<=A(0), 3|s");
  const mod4=n=>((n%4)+4)%4;
  let symbolic=0,numeric=0,leaves=0,maxp=0,maxk=0,accepted=new Set();
  function visit(r,p){if(p>maxp){maxp=p;maxk=r;}}
  function single(k,x,y,p){
    leaves++;
    let q=[[x,y,p]],seen=new Set(),L=24*k+18;
    while(q.length){
      let [a,b,z]=q.pop(),key=a+":"+b+":"+z;
      if(seen.has(key))continue;seen.add(key);numeric++;visit(k,z);
      if(z>=L){accepted.add(k);continue;}
      if(z%2===0){
        if(a%8===0)q.push([a/4,b+3*a/4+42,z+2]);
        q.push([a+b/2+7,b/2,z+1]);
      }else{
        if(a%4===0)q.push([a/4,b+3*a/4+42,z+2]);
        if(b%4===0)q.push([a+b/2+7,b/2,z+1]);
      }
    }
  }
  function rec(r,M,x,y,dx,dy,p){
    if(r>K)return;
    if(r+M>K){single(r,x,y,p);return;}
    symbolic++;visit(r,p);
    // A crossing already certifies that parameter as locally feasible.
    // Other parameters in this cylinder still have to be searched.
    while(r<=K && p>=24*r+18){accepted.add(r);r+=M;x+=dx;y+=dy;}
    if(r>K)return;
    if(r+M>K){single(r,x,y,p);return;}
    if(p%2===0){
      rec(r,M,x+y/2+7,y/2,dx+dy/2,dy/2,p+1);
      const t=mod4(-mod4(x/2)*mod4(dx/2)),a=x+dx*t,b=y+dy*t;
      rec(r+M*t,M*4,a/4,b+3*a/4+42,dx,4*dy+3*dx,p+2);
    }else{
      let t=mod4(-mod4(y)*mod4(dy)),a=x+dx*t,b=y+dy*t;
      rec(r+M*t,M*4,a+b/2+7,b/2,4*dx+2*dy,2*dy,p+1);
      t=mod4(-mod4(x)*mod4(dx));a=x+dx*t;b=y+dy*t;
      rec(r+M*t,M*4,a/4,b+3*a/4+42,dx,4*dy+3*dx,p+2);
    }
  }
  rec(0,1,44,146+14*s,42,126,0);
  return {K,s,symbolic,numeric,leaves,maxp,maxk,accepted:[...accepted].sort((a,b)=>a-b)};
}
// Independent per-parameter BigInt search; returns a deepest word and endpoint.
function direct(k,s=0){
  k=BigInt(k);s=BigInt(s);
  let q=[[42n*k+44n,126n*k+146n+14n*s,0,""]],L=24n*k+18n;
  let maxp=0,witness="",end=null,ok=false,seen=new Set();
  while(q.length){
    let [x,y,p,w]=q.pop(),key=x+":"+y+":"+p;
    if(seen.has(key))continue;seen.add(key);
    if(p>maxp||end===null){maxp=p;witness=w;end=[String(x),String(y)];}
    if(BigInt(p)>=L){ok=true;continue;}
    if(y%2n===0n){const a=x+y/2n+7n,b=y/2n,z=p+1;
      if(z%2||b%2n===0n)q.push([a,b,z,w+"H"]);}
    if(x%4n===0n){const a=x/4n,b=y+3n*a+42n,z=p+2;
      if(z%2||b%2n===0n)q.push([a,b,z,w+"F"]);}
  }
  return {ok,maxp,witness,end};
}
function selftest(){
  let count=0;
  for(const s of [0,3,6,9,12,99]){
    let max=0,accepted=[];
    for(let k=0;k<=2047;k++){
      const d=direct(k,s);max=Math.max(max,d.maxp);
      if(d.ok)accepted.push(k);count++;
    }
    const b=batch(2047,s);
    if(b.maxp!==max||JSON.stringify(b.accepted)!==JSON.stringify(accepted))
      throw Error("batch/direct mismatch "+s);
  }
  return count;
}
module.exports={batch,direct,selftest};
if(require.main===module){
  if(process.argv[2]==="--test"){console.log(JSON.stringify({tests:selftest()}));}
  else if(process.argv[2]==="--direct"){console.log(JSON.stringify(direct(process.argv[3],process.argv[4]||0)));}
  else {const b=batch(Number(process.argv[2]||1073741823),Number(process.argv[3]||0));
    console.log(JSON.stringify(b));console.log(JSON.stringify(direct(b.maxk,b.s)));}
}
