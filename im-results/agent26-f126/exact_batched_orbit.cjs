"use strict";
// Exact-integer block simulation of the authentic F126 normalized root.
// Unlike the independent-choice relaxation, every reset bit is forced.
// This program is experimental; F126RunOrbit.lean supplies source soundness
// for the corresponding guarded run evaluator, not this implementation.
function run(limit, B=4096) {
 if(!Number.isSafeInteger(limit)||limit<0||limit>400000000)throw Error("limit outside Uint32 tape bound");
 if(!Number.isInteger(B)||B<1||B>65536)throw Error("invalid block size");
 let u=12n,mode=0,i=0,maxDebt=0,minTarget=Infinity,events=[],resets=0,direct=0,maxCross=0,batches=0;
 let cap=1024,G=new Uint32Array(cap),X=new Uint32Array(cap),D=new Uint8Array(cap),H=new Uint32Array(cap),len=1;
 G[0]=1;X[0]=14;
 const grow=()=>{cap*=2;let g=new Uint32Array(cap),x=new Uint32Array(cap),d=new Uint8Array(cap),h=new Uint32Array(cap);g.set(G);x.set(X);d.set(D);h.set(H);G=g;X=x;D=d;H=h};
 const push=(g,x,born)=>{if(g<=0||x<=0||g>0xffffffff||x>0xffffffff)throw Error("bad run");if(len===cap)grow();G[len]=g;X[len]=x;D[len]=0;H[len]=born;len++};
 const mask=(1n<<BigInt(B))-1n,P=3n**BigInt(B);let start=Date.now(),buf=[],hitCounts=Array(8).fill(0),crossCounts=Array(12).fill(0),firstSmall=[],hitDepthCounts=Array(12).fill(0),deepEvents=[],streak=0,maxZeroStreak=0;
 function stop(m,g,x,v,j){return {fail:i,mode:m,g,x,low:v.toString(),j,maxDebt,minTarget,events,firstSmall,prefix:Array.from({length:Math.min(len,10)},(_,k)=>[G[len-1-k],X[len-1-k],D[len-1-k]])}}
 while(i<limit){
  // If u=Q*2^B+v initially, after j resets the full coordinate is
  // Q*2^(B-j)*3^j+v. For j<B the omitted term is even, so every parity
  // decision is exact, regardless of the intervening direct additions.
  let v=u&mask,Q=u>>BigInt(B),j=0;
  while(i<limit&&j<B){
   let m=mode;buf.length=1;buf[0]=19;let y,phase,cross=0;
   while(true){
    let a=len-1;
    if(!len||G[a]>=4){y=m?5:6;phase=m;if(!m)buf[buf.length-1]++;if(len){if(G[a]===4){y+=X[a];len--}else G[a]-=4}break}
    const g=G[a],x=X[a];
    if(m&&g===1){
     hitDepthCounts[Math.min(11,cross)]++; if(cross>=2 && deepEvents.length<30)deepEvents.push({i,cross,x,debt:D[a],born:H[a],buf:[...buf],mode,low:(v&65535n).toString(16),prefix:Array.from({length:Math.min(len,6)},(_,k)=>[G[len-1-k],X[len-1-k],D[len-1-k]])});
     if(x<2)return stop(m,g,x,v,j);
     y=3;phase=0;X[a]--;
     if(D[a]===255)throw Error("debt overflow");
     D[a]++;hitCounts[Math.min(7,D[a])]++;
     if(D[a]>maxDebt){maxDebt=D[a];events.push({i,cross,debt:maxDebt,remaining:X[a],born:H[a],age:i-H[a]})}
     if(X[a]<minTarget){minTarget=X[a];firstSmall.push({i,cross,remaining:X[a],debt:D[a],born:H[a]})}
     break
    }
    const need=m?(g===2?4:2):(g===1?3:g===2?4:2);
    if(x<need||g<1||g>3)return stop(m,g,x,v,j);
    const odd=(x-need)%2,base=m?(g===2?5:4):(g===1?4:g===2?3:2);
    if(!m&&g!==1)buf.push(2);buf.push(base+x-need-odd);m=1-odd;cross++;len--;
   }
   maxCross=Math.max(maxCross,cross);crossCounts[Math.min(11,cross)]++;
   for(let k=buf.length-1;k>=0;k--){const n=buf[k];if(!phase)y+=n;else if(n===2)y+=4;else{push(n-2,y+1,i+1);y=3}phase=1-phase}
   // Oldest atom 19 represents actual 2u-5; its conversion gap 17
   // is replaced by the exact normalized parity gap. If preserved,
   // y-19 is the head-independent direct increment parameter.
   if(y===3){
    if(G[len-1]!==17)throw Error("bad oldest gap");
    const bit=Number(v&1n);v=3n*(v>>1n);j++;resets++;mode=0;G[len-1]=1+2*bit;
    streak=bit?0:streak+1;maxZeroStreak=Math.max(maxZeroStreak,streak);
   } else {
    if(y<22)throw Error("missing direct growth");
    v+=BigInt(Math.floor((y-19)/2));mode=y%2;direct++;
   }
   i++;
  }
  u=Q*(j===B?P:(3n**BigInt(j)<<BigInt(B-j)))+v;batches++;
 }
 let length=0,checksum=0,prefix=[];for(let a=len-1;a>=0;a--){length+=G[a]+X[a];checksum=(Math.imul(checksum,65599)+G[a]*17+X[a])|0;if(prefix.length<12)prefix.push([G[a],X[a],D[a]])}
 if(length>15+10*i)throw Error("interior bound exceeded");
 return {i,resets,direct,maxDebt,minTarget,maxCross,events,firstSmall,hitCounts,hitDepthCounts,deepEvents,crossCounts,pairs:len,length,checksum,prefix,mode,bits:u.toString(2).length,low:(u&((1n<<128n)-1n)).toString(16),u:i<=2000?u.toString():undefined,maxZeroStreak,elapsedMs:Date.now()-start,batches}
}
module.exports={run};
if(require.main===module){
 let a=run(1000,1),b=run(1000,512);
 if(a.u!==b.u||a.checksum!==b.checksum||a.mode!==b.mode||JSON.stringify(a.prefix)!==JSON.stringify(b.prefix))throw Error("block/direct disagreement");
 console.log(JSON.stringify({selfCheck:true,limit1000:{...b,u:undefined}},null,2));
 console.log(JSON.stringify(run(Number(process.argv[2]||20000000),Number(process.argv[3]||4096)),null,2));
}
