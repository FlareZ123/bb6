// Exact reset transducer for [8,21,11,20,17,13,11,13,2,22,20,25].
// A reset stores S=0::R, with physical zipper A, L=00. See E2B20-LATE-F1.md.
"use strict";
function reset(s) {
  let out="0",i=0,q=0,non=false,time=0n;
  for(let n=0;n<s.length+5;n++){
    let b=s[i++]||"0";
    if(q===0){
      if(b==="1"){
        if(!non)return {bad:"empty",time,i};
        out+="0";time+=3n;
      }else{q=1;time++}
    }else if(q===1){
      if(b==="0")return {s:out+"101"+s.slice(i),time:time+4n+BigInt(out.length),used:i};
      q=2;out+="100";non=true;time++;
    }else if(q===2){
      time++;
      if(b==="0")q=0;else q=3;
    }else if(q===3){
      if(b==="1")return {bad:"F1",time,i,suffix:s.slice(i-1),out};
      out+="10";q=2;time++;
    }
  }
  return {bad:"fuel",time,i};
}
function main(){
 let s="0101",time=6n,totalChunks=0,maxChunks=0;
 for(let i=0;i<20000;i++){
   let c=[];
   for(let j=0;j<s.length;j+=3){let w=s.slice(j,j+3),p=c.at(-1);
     if(p&&p[0]===w)p[1]++;else c.push([w,1]);}
   totalChunks+=c.length;maxChunks=Math.max(maxChunks,c.length);
   const z=reset(s);
   if([0,1,10,100,500,1000,10000,19000].includes(i))
     console.log("checkpoint",i,String(time),s.length);
   if(z.bad){
     console.log(JSON.stringify({i,time:String(time),length:s.length,scanTime:String(z.time),firstHole:String(time+z.time),reason:z.bad,position:z.i,suffix:z.suffix,totalChunks,maxChunks,c}));
     if(i!==19048||time!==580774572n||z.time!==38147n||z.bad!=="F1"||z.i!==38118)throw Error("unexpected result");
     return;
   }
   time+=z.time;s=z.s;
 }
 throw Error("not found");
}
if(require.main===module)main();
module.exports={reset,main};
