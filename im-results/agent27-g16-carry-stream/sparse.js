"use strict";
// Exact sparse transducer for G16 Spec.v, pinned at 8e3430339d8b8acecf9ce62b6ffd45eeb0ee362b.
// A finite word stores carry times, sum of additions since the previous carry,
// signed carry offset, and sum of trailing additions. All arithmetic is BigInt.
function sparseG16({limit=2000000,maxCycle=1000,onPeriod=()=>{},onBirth=()=>{},onPair=()=>{},onLevel=()=>{},onLift=()=>{}}={}){
  let work=0, peak=0;
  const empty={len:0n,ev:[],tail:0n};
  function append(a,b){
    if(a.len===0n)return b;if(b.len===0n)return a;
    let ev=a.ev.slice(),first=true;
    for(const e of b.ev){ev.push({at:e.at+a.len,k:e.k,add:e.add+(first?a.tail:0n)});first=false;}
    return {len:a.len+b.len,ev,tail:b.tail+(b.ev.length?0n:a.tail)};
  }
  function suffix(w,off){
    if(off===0n)return w;if(off===w.len)return empty;
    if(off<0n||off>w.len)throw Error("offset bounds");
    let lo=0,hi=w.ev.length;while(lo<hi){let mid=(lo+hi)>>1;if(w.ev[mid].at<off)lo=mid+1;else hi=mid;}
    if(!lo||w.ev[lo-1].at+1n!==off)throw Error("cut not after carry");
    return {len:w.len-off,ev:w.ev.slice(lo).map(e=>({at:e.at-off,k:e.k,add:e.add})),tail:w.tail};
  }
  function run(w,x){
    let out=[],add=0n;
    for(const e of w.ev){
      if(++work>limit)throw Error("event work limit "+work);
      let r=x+e.add+e.k;if(r<0n)r=0n;
      if(r%2n){x=(r+9n)/2n;add+=(r+3n)/2n;}
      else{x=r/2n+2n;out.push({at:e.at,k:r/2n-2n,add});add=0n;}
    }
    x+=w.tail;peak=Math.max(peak,out.length);
    return [x,{len:w.len,ev:out,tail:add}];
  }
  function lift(s,x){
    let p;[x,p]=run(s.p,x);
    if(!s.q.ev.length)return {p,q:{len:s.q.len,ev:[],tail:0n}};
    let seen=new Map(),pieces=[];
    for(let i=0;i<maxCycle;i++){
      if(seen.has(x)){let j=seen.get(x),q=empty;onPeriod(s.q,x,i-j);for(let k=0;k<j;k++)p=append(p,pieces[k]);for(let k=j;k<i;k++)q=append(q,pieces[k]);return {p,q};}
      seen.set(x,i);let w;[x,w]=run(s.q,x);pieces.push(w);
    }
    throw Error("period cycle limit");
  }
  function after(s,off){
    if(off<=s.p.len)return {p:suffix(s.p,off),q:s.q};
    let rem=(off-s.p.len)%s.q.len;
    return {p:rem===0n?empty:suffix(s.q,rem),q:s.q};
  }
  function first(s,x){
    if(s.p.ev.length){let e=s.p.ev[0];return {dt:e.at+1n,Q:x+e.add+e.k+4n};}
    if(s.q.ev.length){let e=s.q.ev[0];return {dt:s.p.len+e.at+1n,Q:x+s.p.tail+e.add+e.k+4n};}
    return null;
  }
  function solve(n,callback,anchor){
    let s={p:empty,q:{len:1n,ev:[{at:0n,k:2n,add:0n}],tail:0n}}, x=10n,t=0n,m=2;
    onLevel({s,x:19n,t,m:1,i:0});onLift({s,x:9n,z:19n,m:1});s=lift(s,9n);onLevel({s,x:10n,t,m:2,i:0});
    for(let i=0;i<n;i++){
      if(anchor&&anchor(i,s,x,t,m))return;
      let f=first(s,x);if(!f){callback({trap:true,t,m,work,peak});return;}
      t+=f.dt;let odd=f.Q,v=0;while(odd>0n&&odd%2n===0n){odd/=2n;v++;}
      let hit=odd===1n;callback({t,P:f.Q-2n,m,v,odd,hit,period:s.q.len,periodCarries:s.q.ev.length,prefixCarries:s.p.ev.length,work,peak});
      if(hit||odd<=0n||i+1===n)return;
      s=after(s,f.dt);
      onBirth({i:i+1,s,w:odd,v,t});
      let y=f.Q,z=f.Q+2n;for(let j=0;j<v;j++){y/=2n;onLift({s,x:y,z,m});s=lift(s,y);m++;z-=y;onLevel({s,x:z,t,m,i:i+1});}
      onPair({i:i+1,s,x:(odd+5n)/2n,t});
      onLift({s,x:(odd+5n)/2n,z,m});s=lift(s,(odd+5n)/2n);m++;x=(odd-1n)/2n;onLevel({s,x,t,m,i:i+1});
    }
  }
  return {solve};
}
if (require.main === module) {
  const n=Number(process.argv[2]||25),limit=Number(process.env.G16_EVENT_LIMIT||2000000);
  sparseG16({limit}).solve(n,r=>console.log(JSON.stringify(r,(_,v)=>typeof v==="bigint"?v.toString():v)));
}
module.exports={sparseG16};
