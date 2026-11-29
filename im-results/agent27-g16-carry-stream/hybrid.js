"use strict";
// Fix a rigorously determined anchor stream and execute only its sparse carries
// through the dynamically growing upper stack. The direct tail implementation
// is independent of the period-lifting implementation above the anchor.
const {sparseG16}=require("./sparse.js");
function hybrid(s,x,t,m,limit,callback){
 let tail=[x],count=0,cycles=0,horizon=t,halted=false;let seen=new Map();
 function process(w){
  for(const e of w.ev){
   horizon=t+e.at; // The next top event cannot occur before this carry.
   if(count===limit)return false;
   count++;
   tail[0]+=e.add;let k=e.k;
   for(let i=0;i<tail.length;i++){
    if(i===tail.length-1){
      let Q=tail[i]+k+4n,odd=Q,v=0;while(odd>0n&&odd%2n===0n){odd/=2n;v++;}
      callback({t:t+e.at+1n,P:Q-2n,m:m+tail.length-1,v,odd,hit:odd===1n,anchorCarries:count});
      if(odd<=1n){horizon=t+e.at+1n;halted=true;return false;}
      let y=Q;for(let j=0;j<v;j++){y/=2n;tail[i++]=y;}
      tail[i]=(odd+5n)/2n;tail[i+1]=(odd-1n)/2n;
      break;
    }
    let r=tail[i]+k;if(r<0n)r=0n;
    if(r%2n){tail[i]=(r+9n)/2n;tail[i+1]+=(r+3n)/2n;break;}
    tail[i]=r/2n+2n;k=r/2n-2n;
   }
   horizon=t+e.at+1n;
  }
  tail[0]+=w.tail;t+=w.len;horizon=t;return true;
 }
 if(!process(s.p))return {count,horizon,cycles,halted};
 if(!s.q.ev.length)return {trap:true,count,horizon,cycles,halted};
 while(count<limit){
   const key=tail.join(",");if(seen.has(key))return {trap:true,count,horizon,cycles,halted,previous:seen.get(key)};
   seen.set(key,t);cycles++;
   if(!process(s.q))break;
 }
 return {count,horizon,cycles,halted};
}
if(require.main===module){
 const anchorIndex=Number(process.argv[2]||34),limit=Number(process.argv[3]||10000000),liftLimit=Number(process.argv[4]||6000000);
 let anchor;const stringify=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v);
 sparseG16({limit:liftLimit}).solve(anchorIndex+1,r=>console.log(stringify(r)),(i,s,x,t,m)=>{if(i===anchorIndex){anchor={s,x,t,m};return true;}return false;});
 if(!anchor)throw Error("anchor not reached");
 const result=hybrid(anchor.s,anchor.x,anchor.t,anchor.m,limit,r=>console.log(stringify(r)));
 console.log(stringify({result}));
}
module.exports={hybrid};
