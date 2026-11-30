// Exact BigInt affine mixed-word transfer census. Node.js, no dependencies.
// Assumes the separately documented uniform FarOne depth <=117 for b<2^32.
// Emits disjoint arithmetic families, excluding previous rectangle/F-lift overlaps.
"use strict";
const LIMIT=2n**32n, OLD=2n**24n, MAXW=24;
function gcd(a,b){if(a<0n)a=-a;while(b){[a,b]=[b,a%b]}return a}
function mod(a,m){return (a%m+m)%m}
function linear(a,b,m){let g=gcd(b,m);if(a%g!==0n)return null;let q=m/g;for(let j=0n;j<q;j++)if(mod(a+b*j,m)===0n)return [j,q];throw Error("linear")}
function floor(a,b){if(b<=0n)throw Error("denom");return a>=0n?a/b:-((-a+b-1n)/b)}
function ceil(a,b){return -floor(-a,b)}
function max(a,b){return a>b?a:b}
function min(a,b){return a<b?a:b}
function clip(lo,hi,a,b,mn,mx){
 if(b>0n){lo=max(lo,ceil(mn-a,b));hi=min(hi,floor(mx-a,b))}
 else if(b<0n){lo=max(lo,ceil(a-mx,-b));hi=min(hi,floor(a-mn,-b))}
 else if(a<mn||a>mx)return [1n,0n];
 return [lo,hi]
}
function assert(b,msg){if(!b)throw Error(msg)}
let nodes=0,hits=[],hist={};
function dfs(r,stride,a,b,c,d,p,h,f,w){
 if(r>=LIMIT||p>MAXW)return; nodes++;
 if(h>0&&h%6===0&&p>0){
   const l=linear(a-44n,b,42n);
   if(l){
     const [j,q]=l, rb=r+stride*j,st=stride*q,x=a+b*j,xb=b*q,y=c+d*j,yb=d*q;
     assert((x-44n)%42n===0n&&xb%42n===0n,"x");
     assert((y-3n*x-14n)%42n===0n&&(yb-3n*xb)%42n===0n,"offset");
     const k=(x-44n)/42n,ks=xb/42n,s=(y-3n*x-14n)/14n,ss=(yb-3n*xb)/14n;
     let lo=max(0n,ceil(4n-k,ks)),hi=floor(LIMIT-1n-rb,st);
     lo=max(lo,ceil(118n-18n-BigInt(p)-24n*k,24n*ks));
     if(ss>0n)lo=max(lo,ceil(3n-s,ss));else if(ss<0n)hi=min(hi,floor(s-3n,-ss));else if(s<3n)hi=-1n;
     if(lo<=hi){
       const cnt=hi-lo+1n, v={w,p,h,f,k:k+ks*lo,ks,s:s+ss*lo,ss,rb:rb+st*lo,st,cnt};
       // All parameter points are in the producer strip by a uniform bound:
       // k>=4, s<2^36, k<2^33, hence 7s+42k+58<2^40<2^(24k+25).
       const last=cnt-1n, sm=max(v.s,v.s+ss*last);
       assert(sm<2n**36n&&v.k+ks*last<2n**33n,"producer strip");
       assert(7n*sm+42n*(v.k+ks*last)+58n<2n**40n,"producer strip");
       hits.push(v);hist[p]=(hist[p]??0n)+cnt;
     }
   }
 }
 const H=linear(c,d,p%2===0?2n:4n);
 if(H){const [j,q]=H;dfs(r+stride*j,stride*q,a+b*j+(c+d*j)/2n+7n,b*q+d*q/2n,(c+d*j)/2n,d*q/2n,p+1,h+1,f,w+"H")}
 const F=linear(a,b,p%2===0?8n:4n);
 if(F){const [j,q]=F;dfs(r+stride*j,stride*q,(a+b*j)/4n,b*q/4n,c+d*j+3n*(a+b*j)/4n+42n,d*q+3n*b*q/4n,p+2,h,f+1,w+"F")}
}
dfs(0n,1n,44n,42n,146n,126n,0,0,0,"");
// Verify endpoints against the original exact guards, not the affine recurrence.
function replay(v,i){
 const b=v.rb+v.st*i,k=v.k+v.ks*i,s=v.s+v.ss*i;
 let x=42n*b+44n,y=126n*b+146n,weight=0;
 for(const ch of v.w){
  assert(x>0n&&y>0n&&(x%2n===0n||y%2n===0n),"phase");
  if(ch==="H"){assert(y%2n===0n,"H guard");x=x+y/2n+7n;y/=2n;weight++}
  else {assert(x%4n===0n,"F guard");x/=4n;y+=3n*x+42n;weight+=2}
 }
 assert(x===42n*k+44n&&y===126n*k+146n+14n*s,"replay");
 assert(weight===v.p&&24n*k+18n+BigInt(weight)>117n,"threshold");
 assert(s>0n&&s%3n===0n&&b<LIMIT,"range")
}
// Distinct mixed words and roots cannot merge (see VirtualRootForest.md).
// Old pure-F families from s0=0 are therefore automatically disjoint.
// Intersect the other old families arithmetically to avoid double counting.
let baseOverlap=0n,liftOverlap=0n,net=0n,netHist={};
for(const v of hits){
 replay(v,0n);replay(v,v.cnt-1n);
 let intervals=[];
 let z=clip(0n,v.cnt-1n,v.k,v.ks,0n,OLD-1n);
 z=clip(...z,v.s,v.ss,3n,45n);
 if(z[0]<=z[1]){baseOverlap+=z[1]-z[0]+1n;intervals.push(z)}
 for(let j=3;j<=9;j+=3){
   const P=4n**BigInt(j),C=44n*(P-1n)/42n,alpha=12n*(P-1n),beta=88n*(P-1n)/7n+3n*BigInt(j);
   let t=clip(0n,v.cnt-1n,P*v.k+C,P*v.ks,0n,OLD-1n);
   t=clip(...t,v.s-alpha*v.k-beta,v.ss-alpha*v.ks,3n,45n);
   t=clip(...t,v.k,v.ks,ceil(98n-18n-2n*BigInt(j),24n),2n**33n);
   if(t[0]<=t[1]){liftOverlap+=t[1]-t[0]+1n;intervals.push(t)}
 }
 intervals.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);
 let union=0n,last=-1n;
 for(let [lo,hi] of intervals){lo=max(lo,last+1n);if(lo<=hi){union+=hi-lo+1n;last=hi}}
 net+=v.cnt-union;netHist[v.p]=(netHist[v.p]??0n)+v.cnt-union;
 if(union)v.oldOverlap=intervals;
}
const count=hits.reduce((a,x)=>a+x.cnt,0n);
const summary={nodes,hitFamilies:hits.length,count,hist,baseOverlap,liftOverlap,net,netHist};
const result=process.argv.includes("--families")?{...summary,families:hits}:summary;
console.log(JSON.stringify(result,(_,x)=>typeof x==="bigint"?x.toString():x,2));
assert(nodes===196417&&hits.length===2334&&count===15644160n&&baseOverlap===1n&&liftOverlap===0n&&net===15644159n,"census mismatch");
