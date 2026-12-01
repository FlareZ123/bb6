// Exact Q-credit reduction for the protected short-Q gadget.
// No source replays at astronomical horizons; accepts lifetime-mass oracles.
const s=i=>1n<<BigInt(i);
const sum=xs=>xs.reduce((a,b)=>a+b,0n);
const mass=xs=>sum(xs.map((x,i)=>x*s(i)));
const need=(b,msg)=>{if(!b)throw Error(msg)};
function lifetimes(near,d){
  return near.slice(d).map((c,j)=>{
    let t=s(d+j);need((c.p+1n)%t===0n&&c.p+1n>=2n*t,"normalized row");
    return (c.p+1n)/t-1n;
  });
}
function lifeStep(xs){
  let D=0,out=[];
  for(const x of xs){need(x>=1n,"positive lifetime");if(x===1n)D++;else out.push((x-1n)*s(D))}
  out.push(s(D+1));return out;
}
// Credit carried by a consecutive interval of NEW birth IDs [lo,hi].
// M(t) is weighted mass of the normalized suffix after t gadget rounds.
function creditInterval(d,lo,hi,M){
  need(lo>=1n&&lo<=hi,"birth interval");
  const C=s(d+1);
  return C*(M(hi)-M(lo-1n))-(C+1n)*(hi-lo+1n);
}
// Convert one extra scalar gadget iterate into the next sandwich's near
// rows and leaders. Previous near width n, next scalar width m+1.
function sandwichProjection(n,next){
  const m=next.length-1;
  need(m>=1&&next[0].q===0n,"short-Q near projection");
  return {a:s(m+1)+1n,b:s(n+1)+s(m),
    near:next.slice(0,m).map((r,i)=>({p:next[i+1].q,q:r.p,mark:true}))};
}
function selftest(){
  const N=require("./ninth_obstruction_cross.js"),S=require("./saturated_barrier.js"),E=require("./frontier_slp.js");
  const A=N.makeRecovery(S,E),{row}=A;
  let cases=0,steps=0,groups=0,projectionChecks=0;
  let seed=127813;function rng(k){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%k}
  for(let c=0;c<24;c++){
    const d=2+rng(5),l=1+rng(9),T=128;
    let near=Array.from({length:d},(_,i)=>row(2n+BigInt(T+1)*s(i),i===0?0n:BigInt(rng(100)+1),true));
    near.push(...Array.from({length:l},(_,i)=>row(s(d+i)*BigInt(2+rng(12))-1n,BigInt(1+rng(10000)),true)));
    const initial=near.map((r,i)=>r.q+s(i)),oldWidth=near.length;
    const init=initial.slice(d),M=[mass(lifetimes(near,d))];
    // Initial suffix birth IDs are 1-l,...,0, new births are 1,...,T.
    let intervals=Array.from({length:l},(_,j)=>({lo:BigInt(1-l+j),hi:BigInt(1-l+j)}));
    let birthRank=Array.from({length:l},(_,i)=>d+i),X=lifetimes(near,d);
    for(let t=1;t<=T;t++){
      const n=near.length,Y=lifeStep(X),out=[],next=A.gadgetScalar(near);let pending=null;
      for(let j=0;j<X.length;j++){
        const a=intervals[j];if(pending===null)pending=a.lo;
        if(X[j]===1n)continue;out.push({lo:pending,hi:a.hi});pending=null;
      }
      out.push({lo:pending===null?BigInt(t):pending,hi:BigInt(t)});
      birthRank.push(d+out.length-1);M.push(mass(Y));
      need(M[t]===M[t-1]+s(X.length)+1n,"lifetime mass");
      need(JSON.stringify(lifetimes(next,d).map(String))===JSON.stringify(Y.map(String)),"lifetime projection");
      for(let j=0;j<out.length;j++){
        const {lo,hi}=out[j],rank=d+j,r=next[rank];
        let credit=0n,initialCount=0n;
        for(let i=lo;i<=hi&&i<=0n;i++){credit+=init[Number(i)+l-1];initialCount++}
        if(hi>=1n)credit+=creditInterval(d,lo<1n?1n:lo,hi,i=>M[Number(i)]);
        need(credit===r.q+s(rank),"interval credit");
        for(let id=lo;id<=hi;id++)need(rank<=birthRank[Number(id)+l-1],"rank monotonicity");
        if(initialCount===0n)need((credit+hi-lo+1n)%s(rank+1)===0n,"ancestry congruence");
        groups++;
      }
      need(sum(next.map((r,i)=>r.q+s(i)))===sum(initial)+s(d+1)*(M[t]-M[0])-(s(d+1)+1n)*BigInt(t),"total credit");
      need(next.length===d+Y.length&&n>=d,"width");
      intervals=out;X=Y;near=next;steps++;
    }
    cases++;
  }
  for(const n of [2,3,4,5,6]){
    const B=s(n),F=Array.from({length:n},(_,i)=>row(i>=2&&i%3===2?2n*s(i):8n*s(i)+5n,2n+3n*s(i))),
      L=[28n,8n,80n,96n,128n].map((p,i)=>row(p*B,7n+(5n*B<<BigInt(i)))),
      y=64n*B+19n,X=[{z:7n,r:5n,mark:false},{z:3n,r:6n,mark:true},{z:8n,r:9n,mark:true}],U=[["1101011",1n]];
    let g=A.firstBoundary(F,row(2n*B-1n,5n*B+9n),L,128n*B-1n,192n*B+7n,48n*B+11n,y,A.tailParts(X,U));
    g=A.evaluateSweep(g);let p=A.afterSweepTail(g,y,X,U),q=sandwichProjection(g.near.length,A.gadgetScalar(g.near));
    need(p.a===q.a&&p.b===q.b&&p.near.length===q.near.length&&p.near.every((r,i)=>r.p===q.near[i].p&&r.q===q.near[i].q&&r.mark===q.near[i].mark),"sandwich projection");
    projectionChecks++;
  }
  return {cases,steps,groups,projectionChecks};
}

function powerTwoDiagnostic(max=4096){
  const d=10;
  let xs=[{x:1n,credit:s(68)-513n,initial:true}],out=[];
  for(let t=1;t<=max;t++){
    const n=xs.length;let D=0,Y=[],credit=0n,initial=false;
    for(const a of xs){
      credit+=a.credit;initial ||= a.initial;
      if(a.x===1n){D++;continue}
      Y.push({x:(a.x-1n)*s(D),credit,initial});credit=0n;initial=false;
    }
    Y.push({x:s(D+1),credit:credit+s(d+n+1)-1n,initial});xs=Y;
    if((t&(t-1))===0){
      let failed=0;
      for(let j=0;j<xs.length;j++){
        const a=xs[j],P=a.credit-s(d+j);
        if(!a.initial&&P%2n===0n&&P<3n*BigInt(t)*s(d+j-1))failed++;
      }
      out.push({t,width:xs.length,failed});
    }
  }
  return out;
}
if(typeof module!=="undefined")module.exports={lifetimes,lifeStep,creditInterval,sandwichProjection,selftest,powerTwoDiagnostic};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(process.argv[2]==="diagnostic"?powerTwoDiagnostic(Number(process.argv[3]||4096)):selftest()));
