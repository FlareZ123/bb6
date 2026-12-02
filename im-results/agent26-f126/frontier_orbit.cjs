"use strict";
// Exact recursive arithmetic with resumable packed state and arithmetic trap detection.
// Derived from recursive_orbit.cjs; this is discovery, not a kernel proof.
function run(limit, leafSize=512, maxBlock=2**24, opts={}){
 if(!Number.isSafeInteger(limit)||limit<0||limit>1800000000)throw Error("limit outside checked 32-bit range");
 if(!Number.isSafeInteger(leafSize)||leafSize<1||!Number.isSafeInteger(maxBlock)||maxBlock<leafSize)throw Error("invalid block size");
 const SHIFT=20, CHUNK=1<<SHIFT, MASK=CHUNK-1, P=[new Uint16Array(CHUNK)], overflow=new Map(), debt=new Map(), short=new Set();
 let len=1,u=12n,mode=0,i=0,resets=0,direct=0,fail=null,maxDebt=0,minTarget=Infinity,maxCross=0,streak=0,maxZeroStreak=0;
 P[0][0]=(1<<8)|14;
 function raw(a){return P[a>>>SHIFT][a&MASK]}
 function get(a){let p=raw(a);return p?[p>>>8,p&255]:overflow.get(a)}
 function set(a,g,x){
  if(!Number.isSafeInteger(g)||!Number.isSafeInteger(x)||g<=0||x<=0||g>0xffffffff||x>0xffffffff)throw Error("invalid pair");
  const c=a>>>SHIFT;if(c===P.length)P.push(new Uint16Array(CHUNK));
  if(g<=255&&x<=255){P[c][a&MASK]=(g<<8)|x;overflow.delete(a)}
  else{P[c][a&MASK]=0;overflow.set(a,[g,x])}
 }
 function push(g,x){if(x<6)throw Error("new short run");debt.delete(len);short.delete(len);set(len++,g,x)}
 function cleanup(a,b){for(let j=a;j<b;j++){debt.delete(j);short.delete(j);overflow.delete(j)}}
 const hitCounts=Array(8).fill(0),hitDepthCounts=Array(12).fill(0),crossCounts=Array(12).fill(0);
 let buf=[],deepEvents=[],newDebt=[],firstSmall=[],uncoveredDeep=[],outsideGuard=[],nUncovered=0,nOutside=0,maxShort=0;
 const start=Date.now();let leaves=0,joins=0,topBlocks=0;
 const omitted=[],riskRows=[],crossed=[];let riskCount=0,riskMatch=null,audit=null;
 const format="F126-frontier-v1-le";
 function readAll(fs,fd,b){for(let j=0;j<b.length;){const n=fs.readSync(fd,b,j,b.length-j,null);if(!n)throw Error("truncated checkpoint");j+=n}}
 function writeAll(fs,fd,b){for(let j=0;j<b.length;){const n=fs.writeSync(fd,b,j,b.length-j);if(!n)throw Error("checkpoint write failed");j+=n}}
 function restore(path){
   const fs=require("node:fs"),fd=fs.openSync(path,"r");
   try{
    const h=Buffer.alloc(8);readAll(fs,fd,h);
    if(h.toString("ascii",0,4)!=="F126")throw Error("bad checkpoint magic");
    const nb=h.readUInt32LE(4);if(nb>128*1024*1024)throw Error("oversized checkpoint metadata");
    const b=Buffer.alloc(nb);readAll(fs,fd,b);const m=JSON.parse(b.toString("utf8"));
    if(m.format!==format||m.fail||!Number.isSafeInteger(m.i)||m.i<0||m.i>limit||
       !Number.isSafeInteger(m.len)||m.len<0||m.len>0xffffffff||
       m.resets+m.direct!==m.i||![0,1].includes(m.mode)||
       !Number.isSafeInteger(m.headBytes)||m.headBytes<1||m.headBytes>135000000)throw Error("incompatible checkpoint");
    const head=Buffer.alloc(m.headBytes);readAll(fs,fd,head);u=BigInt("0x"+head.toString("hex"));
    i=m.i;len=m.len;mode=m.mode;resets=m.resets;direct=m.direct;
    maxDebt=m.maxDebt;minTarget=m.minTarget??Infinity;maxCross=m.maxCross;streak=m.streak;maxZeroStreak=m.maxZeroStreak;
    P.length=0;for(let a=0;a<Math.max(1,len);a+=CHUNK){const p=new Uint16Array(CHUNK);P.push(p);
      readAll(fs,fd,Buffer.from(p.buffer,0,2*Math.min(CHUNK,Math.max(0,len-a))))}
    overflow.clear();for(const [a,gx] of m.overflow)overflow.set(a,gx);
    debt.clear();for(const [a,d] of m.debt)debt.set(a,d);
    short.clear();for(const a of m.short)short.add(a);
    const end=Buffer.alloc(1);if(fs.readSync(fd,end,0,1,null)!==0)throw Error("checkpoint trailing bytes");
   }finally{fs.closeSync(fd)}
 }
 if(opts.resume)restore(opts.resume);
 const startIndex=i;
 function save(path,hex){
   const fs=require("node:fs"),fd=fs.openSync(path,"wx");
   try{
    const head=Buffer.from(hex.length%2?"0"+hex:hex,"hex");
    const m=Buffer.from(JSON.stringify({format,i,len,mode,resets,direct,headBytes:head.length,
      overflow:[...overflow],debt:[...debt],short:[...short],maxDebt,minTarget,maxCross,streak,maxZeroStreak,fail}));
    const h=Buffer.alloc(8);h.write("F126",0,"ascii");h.writeUInt32LE(m.length,4);
    writeAll(fs,fd,h);writeAll(fs,fd,m);writeAll(fs,fd,head);
    for(let a=0;a<len;a+=CHUNK)writeAll(fs,fd,Buffer.from(P[a>>>SHIFT].buffer,0,2*Math.min(CHUNK,len-a)));
   }finally{fs.closeSync(fd)}
 }
 function pow3mod(n,m){let x=3n&m,r=1n&m;while(n){if(n%2)r=r*x&m;x=x*x&m;n=Math.floor(n/2)}return r}
 // In a recursive low call, a frame omitted Q*2^k. After j resets
 // that exact omitted contribution is Q*2^(k-j)*3^j. Summing
 // every live frame gives the true low bits even at a leaf boundary.
 function exactLow(v,width){
   const m=mask(width);let h=v&m;
   for(const f of omitted){const j=resets-f.start,shift=f.k-j;
     if(shift<0)throw Error("omitted frame expired");
     if(shift>=width)continue;
     const mm=mask(width-shift);
     h=(h+((((f.Q&mm)*pow3mod(j,mm))&mm)<<BigInt(shift)))&m;
   }
   return h
 }
 function tapeStats(){
   let length=0,checksum=0,maxGap=0,maxRun=0;
   for(let a=len-1;a>=0;a--){const [g,x]=get(a);length+=g+x;checksum=(Math.imul(checksum,65599)+17*g+x)|0;maxGap=Math.max(maxGap,g);maxRun=Math.max(maxRun,x)}
   return {length,checksum,maxGap,maxRun}
 }
 const masks=new Map(),powers=new Map([[0,1n]]);
 function mask(k){let a=masks.get(k);if(a===undefined){a=(1n<<BigInt(k))-1n;masks.set(k,a)}return a}
 function pow3(k){let p=powers.get(k);if(p===undefined){p=3n**BigInt(k);powers.set(k,p)}return p}
 function snapshot(n=8){return Array.from({length:Math.min(len,n)},(_,j)=>{let a=len-1-j;return [...get(a),debt.get(a)||0]})}
 // Every complete newly emitted run is checked >=6 in push. Thus the set
 // of shorter live runs is exactly maintained by hits, crossings and merges.
 function checkGuard(){
  maxShort=Math.max(maxShort,short.size);
  if(!short.size)return;
  let ok=false;
  if(short.size===1){
   const a=short.values().next().value,[g,x]=get(a),d=len-1-a;
   if(g===1&&d===0)ok=x>=3+mode;
   if(g===1&&d===1&&!mode){
    const [b,z]=get(len-1);
    if(z>=6&&b===1)ok=x>=3+(z%2?2:0);
    if(z>=6&&b===3)ok=x>=3+(z%2?0:1);
   }
   if(g===1&&d===2&&!mode){
    const [b,z]=get(len-1),[c,t]=get(len-2);
    ok=(b===1||b===3)&&z===6&&c===4&&t>=6&&x>=5;
   }
  }
  if(!ok){nOutside++;if(outsideGuard.length<40)outsideGuard.push({i,mode,short:[...short].map(a=>[len-1-a,...get(a)]),prefix:snapshot()})}
 }
 function leaf(v,k){
  leaves++;let j=0;
  while(i<limit&&j<k&&!fail){
   let m=mode;buf.length=1;buf[0]=19;crossed.length=0;let y,phase,cross=0,origLen=len;
   while(true){
    const a=len-1,p=len?raw(a):0;let g=p>>>8,x=p&255;
    if(len&&!p)[g,x]=overflow.get(a);
    if(!len||g>=4){
     y=m?5:6;phase=m;if(!m)buf[buf.length-1]++;
     if(len){if(g===4){y+=x;len--}else set(a,g-4,x)}break
    }
    if(m&&g===1){
     if(x<2){fail={i,m,g,x,cross,mode};len=origLen;break}
     const oldDebt=debt.get(a)||0;
     hitDepthCounts[Math.min(11,cross)]++;
     if(cross>=2){
      const shape=buf.length===4&&((buf[1]===2&&buf[2]===6)||(buf[1]===6&&buf[2]===2))&&buf[3]>=2;
      // Only a Long suffix may enter the two-buffer protection theorem.
      let tailLong=true;for(const z of short)if(z<a)tailLong=false;
      const covered=shape&&x>=6&&tailLong;
      const nb=64;
      let event={i,cross,x,debt:oldDebt,buf:[...buf],mode,knownLow:exactLow(v,nb).toString(16),knownBits:nb,covered,prefix:snapshot(6),crossed:crossed.map(p=>[...p])};
      // Critical upstream: first A3 contributes extra 2 and a
      // multiple-of-four middle atom; second A1/F3 contributes an
      // even atom. The first F1 hit leaves marker length five.
      if(cross===2&&buf.length===4&&buf[1]===2&&buf[2]>=4&&buf[2]%4===0&&buf[3]>=6&&buf[3]%2===0&&x===6&&mode===0&&a>0){
        const q=buf[2]/4-1,required=q+2;
        const even=crossed[0][0]===3&&crossed[0][1]===4*(q+1)&&crossed[1][0]===3&&crossed[1][1]===buf[3]-2;
        const odd=crossed[0][0]===3&&crossed[0][1]===4*q+5&&crossed[1][0]===1&&crossed[1][1]===buf[3]-1;
        if(!even&&!odd)throw Error("critical buffer predecessor mismatch");
        const residue=exactLow(v,required+1),match=residue===(1n<<BigInt(required));
        const row={...event,q,required,residue:residue.toString(16),match,predictedGateIndex:i+q+4};
        riskCount++;if(riskRows.length<10000)riskRows.push(row);
        if(match){if(riskMatch)throw Error("multiple simultaneous critical predictions");riskMatch=row}
      }
      if(deepEvents.length<100)deepEvents.push(event);
      if(!covered){nUncovered++;if(uncoveredDeep.length<40)uncoveredDeep.push(event)}
     }
     y=3;phase=0;set(a,1,x-1);debt.set(a,oldDebt+1);if(x-1<6)short.add(a);
     hitCounts[Math.min(7,oldDebt+1)]++;
     if(oldDebt+1>maxDebt){maxDebt=oldDebt+1;newDebt.push({i,cross,debt:maxDebt,remaining:x-1})}
     if(x-1<minTarget){minTarget=x-1;firstSmall.push({i,cross,remaining:x-1,debt:oldDebt+1})}
     break
    }
    const need=m?(g===2?4:2):(g===1?3:g===2?4:2);
    if(x<need||g<1||g>3){fail={i,m,g,x,cross,mode};len=origLen;break}
    const odd=(x-need)%2,base=m?(g===2?5:4):(g===1?4:g===2?3:2);
    crossed.push([g,x]);if(!m&&g!==1)buf.push(2);buf.push(base+x-need-odd);m=1-odd;len--;cross++;
   }
   if(fail)break;
   cleanup(len,origLen);maxCross=Math.max(maxCross,cross);crossCounts[Math.min(11,cross)]++;
   for(let b=buf.length-1;b>=0;b--){const n=buf[b];if(!phase)y+=n;else if(n===2)y+=4;else{push(n-2,y+1);y=3}phase=1-phase}
   if(y===3){
    const [g,x]=get(len-1);if(g!==17)throw Error("oldest gap not 17");
    const bit=Number(v&1n);v=3n*(v>>1n);set(len-1,1+2*bit,x);j++;resets++;mode=0;
    streak=bit?0:streak+1;maxZeroStreak=Math.max(maxZeroStreak,streak);
   }else{
    if(y<22)throw Error("missing direct growth");
    v+=BigInt(Math.floor((y-19)/2));mode=y%2;direct++;
   }
   i++;checkGuard();
   if(opts.auditAt===i){audit={i,resets,direct,pairs:len,mode,low:exactLow(v,128).toString(16),...tapeStats()}}
   if(riskMatch&&i>riskMatch.predictedGateIndex)throw Error("critical barrier failed to reach predicted gate");
  }
  return {u:v,j};
 }
 // Split U=Q*2^k+v. For j<=k executed resets, the omitted high
 // component is Q*2^(k-j)*3^j, independently of direct additions.
 function low(U,k){
  const Q=U>>BigInt(k),v=Q?U&mask(k):U;
  if(Q)omitted.push({Q,k,start:resets});
  const r=block(v,k);
  if(Q){omitted.pop();r.u+=Q*pow3(r.j)<<BigInt(k-r.j);joins++}
  return r;
 }
 function block(v,k){
  if(k<=leafSize)return leaf(v,k);
  const a=Math.floor(k/2),b=k-a,r=low(v,a);
  if(r.j<a||i===limit||fail)return r;
  const s=low(r.u,b);return {u:s.u,j:r.j+s.j};
 }
 let k=Math.min(maxBlock,Math.max(leafSize,2**Math.ceil(Math.log2(Math.max(1,Math.min(limit,4096))))));
 while(i<limit&&!fail){const r=low(u,k);u=r.u;topBlocks++;k=Math.min(maxBlock,2*k)}
 const {length,checksum,maxGap,maxRun}=tapeStats();
 if(length>15+10*i)throw Error("interior bound exceeded");
 const hex=u.toString(16),bits=(hex.length-1)*4+(32-Math.clz32(parseInt(hex[0],16)));
 if(riskMatch&&fail&&fail.i!==riskMatch.predictedGateIndex)throw Error('critical prediction wrong failure index');
 if(opts.checkpoint)save(opts.checkpoint,hex);
 return {startIndex,i,resets,direct,riskCount,riskRows,riskMatch,audit,maxDebt,minTarget,maxCross,maxShort,hitCounts,hitDepthCounts,crossCounts,newDebt,firstSmall,deepEvents,nUncovered,uncoveredDeep,nOutside,outsideGuard,pairs:len,length,checksum,prefix:snapshot(12),mode,bits,low:(u&mask(128)).toString(16),u:i<=2000?u.toString():undefined,maxGap,maxRun,maxZeroStreak,overflowPairs:overflow.size,fail,elapsedMs:Date.now()-start,leaves,joins,topBlocks};
}

module.exports={run};
if(require.main===module){
 const a=run(2000,1,128),b=run(2000,512,8192);
 for(const k of ["i","resets","direct","maxDebt","minTarget","maxCross","pairs","length","checksum","prefix","mode","bits","low","u","maxZeroStreak","fail"])
   if(JSON.stringify(a[k])!==JSON.stringify(b[k]))throw Error("recursive vs small leaf mismatch "+k);
 console.log(JSON.stringify({selfCheck:true},null,2));
 console.log(JSON.stringify(run(Number(process.argv[2]||30000000),Number(process.argv[3]||512),Number(process.argv[4]||16777216),{checkpoint:process.env.F126_CHECKPOINT,resume:process.env.F126_RESUME,auditAt:Number(process.env.F126_AUDIT_AT||0)}),null,2));
}
