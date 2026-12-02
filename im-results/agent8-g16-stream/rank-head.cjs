'use strict';
// Exact finite rope, normalized by incoming state + head. Rank tree contains no rope nodes.
function solve(K,D,{cap=1000000,chunk=64,log=()=>{}}={}){
 let tid=0,transfers=0,peakTails=0;
 function arena(){let cache=new Map();function leaf(us){let key='l'+us.join(','),t=cache.get(key);if(!t){if(cache.size>=cap)throw Error('tail cap');t={id:++tid,n:BigInt(us.length),sum:us.reduce((a,b)=>a+b,0n),us};cache.set(key,t)}return t}function join(l,v,r){if(l.us&&r.us&&l.us.length+r.us.length+2<=chunk)return leaf([...l.us,v,...r.us]);let key='j'+l.id+','+v+','+r.id,t=cache.get(key);if(!t){if(cache.size>=cap)throw Error('tail cap');t={id:++tid,n:l.n+1n+r.n,sum:l.sum+v+r.sum,l,v,r};cache.set(key,t)}return t}function word(us){return us.length?{h:us[0],t:leaf(us.slice(1))}:null}function cat(a,b){return !a?b:!b?a:{h:a.h,t:join(a.t,b.h,b.t)}}function bump(w,d){return !w||!d?w:{h:w.h+d,t:w.t}}return {leaf,join,word,cat,bump,size:()=>cache.size}}
 const len=w=>w?w.t.n+1n:0n,sum=w=>w?w.h+w.t.sum:0n;
 let a=arena(),r=null,p=a.word([64n]),k=K;while(k){if(k&1n)r=a.cat(r,p);k>>=1n;if(k)p=a.cat(p,p)}let W=a.cat(a.word([25n,18n,75n]),r),rankRoots=[],heads=[],rows=[];
 for(let d=0;d<D;d++){
  if(!W)throw Error('upper K extinct at depth '+d);if(W.h===6n)throw Error('GATE at depth '+d);
  heads.push(String(W.h));let out=arena(),count=0,scalars=0;
  function get(t,s){let cache=t.cache||(t.cache=new Map()),v=cache.get(s);if(v)return v;
   let y=0n,b=0n,o,rank;
   if(t.us){let us=[],bits=0n,i=0;for(let u of [s,...t.us]){let z=y+u,e=z%2n;y=(z-2n+5n*e)/2n;b+=z-y;scalars++;if(!e){us.push(b);b=0n;bits|=1n<<BigInt(i)}i++}o=out.word(us);rank={n:t.n+1n,cnt:BigInt(us.length),bits}}
   else{let l=get(t.l,s),r=get(t.r,l.y+t.v);y=r.y;b=r.o?r.b:l.b+r.b;o=out.cat(l.o,out.bump(r.o,l.b));rank={n:t.n+1n,cnt:l.rank.cnt+r.rank.cnt,l:l.rank,r:r.rank}}
   if(s+t.sum!==y+b+sum(o)||rank.cnt!==len(o))throw Error('flux/rank');v={y,b,o,rank};cache.set(s,v);count++;return v
  }
  let t=get(W.t,W.h);W=t.o;rankRoots.push(t.rank);transfers+=count;peakTails=Math.max(peakTails,out.size());let row={depth:d+1,head:W?.h.toString(),length:String(len(W)),tails:out.size(),transfers:count,scalars};rows.push(row);log(row);a=out;
 }
 if(!W)throw Error('upper K extinct at final depth');
 function select(r,j){if(j<1n||j>r.cnt)throw Error('rank out of range');if(r.bits!==undefined){let i=0n,b=r.bits;while(b){i++;if((b&1n)&&!--j)return i;b>>=1n}throw Error('rank leaf')}if(j<=r.l.cnt)return select(r.l,j);return r.l.n+select(r.r,j-r.l.cnt)}
 let j=1n,chain=[j];for(let i=D-1;i>=0;i--){j=select(rankRoots[i],j);chain.push(j)}
 let firstLive=j>3n?j-3n:0n;
 return {upper:String(K),depth:D,firstLive:String(firstLive),shorter:String(firstLive-1n),sourceRows:String(15n+8n*(firstLive-1n)),head:String(W.h),peakTails,transfers,totalTails:tid,chain:chain.map(String),heads,rows};
}
if(require.main===module){let d=Number(process.argv[2]),k=process.argv[3]?BigInt(process.argv[3]):1n<<BigInt(d),cap=Number(process.argv[4]||1000000),r=solve(k,d,{cap,log:r=>console.log(JSON.stringify(r))});console.log('RESULT',JSON.stringify(r))}
module.exports={solve};
