// F421 exact event-carry capacity and D-origin recovery. Node.js, BigInt only.
function min(a,b){return a<b?a:b}

function choose2(n){return n*(n-1n)/2n}

function capacity(H,c){
  const e=c.mark?1n:0n;
  let k=min(2n*H+e,H+(c.p+e)/2n);
  if((c.p+e)%2n===1n)k=min(k,c.p);
  if(!c.mark&&c.p>0n&&c.q<2n)return 0n;
  if(c.mark&&c.p>1n&&c.q===0n)k=min(k,1n);
  return k;
}

function maxRegular(rows){let H=0n;for(let i=rows.length-1;i>=0;i--)H=capacity(H,rows[i]);return H}

function carryBlock(a,b,rows,k=maxRegular(rows)){
  if(b<2n||k<0n||k>maxRegular(rows))throw Error("inadmissible block");
  let K=k,cost=k*(8n*a+8n*b+16n)+12n*k*(k-1n),out=[];
  for(const c of rows){
    let e=c.mark?1n:0n,v=min(K,c.p),h=(v+e)/2n,B=v-h,next=K-h;
    cost+=4n*(v*c.p-choose2(v))+8n*(next*c.q+choose2(B)+e*B+(K-v)*h);
    out.push({p:c.p-v,q:c.q+h,mark:(v+e)%2n===1n});K=next;
  }
  if(K!==0n)throw Error("borrow beyond prefix");
  return {a:a+2n*k,b:b+k,rows:out,cost,k};
}

function regularStep(a,b,rows){
  let j=0;
  while(j<rows.length&&!rows[j].mark){if(rows[j].p>0n&&rows[j].q<2n)return null;j++}
  if(j===rows.length||rows[j].p===0n)return null;
  let out=rows.map(c=>({...c})),cost=8n*a+8n*b+16n;
  for(let i=0;i<=j;i++){const c=rows[i];cost+=4n*c.p;
    if(i<j){cost+=8n*c.q;if(c.p>0n)out[i]={p:c.p-1n,q:c.q,mark:true}}
    else out[i]={p:c.p-1n,q:c.q+1n,mark:false};
  }
  return {a:a+2n,b:b+1n,rows:out,cost};
}

function rowParts(rows){
  const out=[];for(const c of rows){out.push(["10",c.p]);if(c.mark)out.push(["00",1n]);out.push(["01",c.q])}return out;
}

function frameParts(a,b,rows,tail=[]){return [["10",a],["01",b],...rowParts(rows),...tail]}

function normalize(b,rows){
  let out=[];for(const c of rows){if(c.p===0n&&!c.mark){if(out.length)out[out.length-1].q+=c.q;else b+=c.q}else out.push({...c})}return {b,rows:out};
}

function segCost(rows){return rows.reduce((z,c)=>z+4n*c.p+8n*c.q+4n,0n)}

function afterBlockBoundary(a,b,rows,T,U){
  // D-origin invariant: initial rows all marked, p>=2; after maximal
  // block short clear Q=1 has seen exactly one terminal and no borrows.
  ({b,rows}=normalize(b,rows));
  let prev=b,ss=[];
  for(let i=0;i<rows.length;i++){
    const c=rows[i];
    if(c.mark){
      if(c.p!==0n||c.q<1n||prev<2n)throw Error("unexpected marked boundary");
      const V=[["01",c.q-1n],...rowParts(rows.slice(i+1)),["10",T],["011",1n],...U];
      return {kind:"D",a:1n,b:a+1n,rows:ss,T:prev,U:V,cost:8n*a+segCost(ss)+4n*prev+13n};
    }
    if(c.p===0n||prev<2n||c.q===0n)throw Error("noncanonical clear row");
    ss.push({p:prev,q:c.p-1n,mark:true});
    if(c.q===1n){
      let V;
      if(i+1===rows.length)V=[["0",1n],["10",T-1n],["011",1n],...U];
      else{
        const d=rows[i+1];if(d.p===0n)throw Error("short Q not followed by positive P");
        V=[["0",1n],["10",d.p-1n],...(d.mark?[["00",1n]]:[]),["01",d.q],...rowParts(rows.slice(i+2)),["10",T],["011",1n],...U];
      }
      return {kind:"E-short",parts:frameParts(1n,a+1n,ss,[["10",1n],...V]),cost:8n*a+segCost(ss)+13n};
    }
    prev=c.q;
  }
  ss.push({p:prev,q:T-1n,mark:true});
  return {kind:"E-tail",parts:frameParts(1n,a+1n,ss,[["10",1n],...U]),cost:8n*a+segCost(ss)+13n};
}

function recover(a,b,rows,T,U=[]){
  if(a<1n||b<2n||T<2n||rows.some(c=>!c.mark||c.p<2n||c.q<0n))throw Error("bad D-origin frame");
  const width=rows.length;let cost=0n,k=0n,d=0,trace=[];
  for(;;){
    let s=carryBlock(a,b,rows);cost+=s.cost;k+=s.k;
    let r=afterBlockBoundary(s.a,s.b,s.rows,T,U);cost+=r.cost;
    trace.push({width:rows.length,k:s.k,kind:r.kind});
    if(r.kind!=="D")return {parts:r.parts,cost,k,d,kind:r.kind,trace};
    if(r.rows.length>=rows.length||++d>width)throw Error("D width did not decrease");
    ({a,b,rows,T,U}=r);
  }
}

function materialize(parts){return parts.map(([s,n])=>{if(n<0n||n>1000000n)throw Error("test bound");return s.repeat(Number(n))}).join("")}

function primitiveCheck(input,output,n){
  const tr=[[[1,1,1],[0,-1,2]],[[1,1,2],[0,1,2]],[[1,-1,3],[0,1,1]],[[1,-1,0],[0,-1,4]],[[1,-1,3],[1,-1,5]],[[1,-1,3],null]];
  let ones=new Set([1]),head=0,state=3;
  for(let i=0;i<input.length;i++)if(input[i]==="1")ones.add(-i);
  if(n>2000000n)throw Error("test primitive bound");
  for(let i=0;i<Number(n);i++){
    let t=tr[state][ones.has(head)?1:0];if(!t)throw Error("F1 queried in certified path");
    if(t[0])ones.add(head);else ones.delete(head);head+=t[1];state=t[2];
  }
  let exp=new Set([head+1]);for(let i=0;i<output.length;i++)if(output[i]==="1")exp.add(head-i);
  if(state!==3||ones.size!==exp.size||[...ones].some(x=>!exp.has(x)))throw Error("literal endpoint mismatch");
}

function eqRows(xs,ys){return xs.length===ys.length&&xs.every((x,i)=>x.p===ys[i].p&&x.q===ys[i].q&&x.mark===ys[i].mark)}

function selftest(){
  let seed=0xF4213AC1;
  function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
  let largest=0n,short=0,tail=0,dCases=0,maxD=0,zeroEnds=0,shortEnds=0,nonzero=0;
  const U=[["11101001",1n]];
  for(let t=0;t<2000;t++){
    const a=BigInt(1+rnd(8)),b=BigInt(2+rnd(8)),rows=Array.from({length:rnd(9)},()=>({p:BigInt(rnd(12)),q:BigInt(rnd(5)),mark:rnd(2)===1}));
    const cap=maxRegular(rows),s=carryBlock(a,b,rows,cap);
    let z={a,b,rows,cost:0n},n=0n;
    for(;;){let r=regularStep(z.a,z.b,z.rows);if(!r)break;z={...r,cost:z.cost+r.cost};n++;if(n>cap)throw Error("capacity too small")}
    if(n!==cap||z.a!==s.a||z.b!==s.b||z.cost!==s.cost||!eqRows(z.rows,s.rows))throw Error("capacity/clock/endpoint mismatch");
    if(cap>0n)nonzero++;if(s.rows.some(c=>c.p===0n&&c.mark))zeroEnds++;if(s.rows.some(c=>c.p>0n&&!c.mark&&c.q===1n))shortEnds++;
    primitiveCheck(materialize(frameParts(a,b,rows,U)),materialize(frameParts(s.a,s.b,s.rows,U)),s.cost);
    if(s.cost>largest)largest=s.cost;
    const k=BigInt(rnd(Number(cap+1n))),v=carryBlock(a,b,rows,k);
    primitiveCheck(materialize(frameParts(a,b,rows,U)),materialize(frameParts(v.a,v.b,v.rows,U)),v.cost);
  }
  for(let t=0;t<1500;t++){
    const a=BigInt(1+rnd(7)),b=BigInt(2+rnd(8)),T=BigInt(2+rnd(10));
    const rows=Array.from({length:rnd(10)},()=>({p:BigInt(2+rnd(13)),q:BigInt(rnd(8)),mark:true}));
    let r=recover(a,b,rows,T,U);
    primitiveCheck(materialize(frameParts(a,b,rows,[["10",T],["011",1n],...U])),materialize(r.parts),r.cost);
    if(r.kind==="E-short")short++;else tail++;if(r.d)dCases++;maxD=Math.max(maxD,r.d);if(r.cost>largest)largest=r.cost;
  }
  return {seed:"0xF4213AC1",arbitraryBlocks:2000,positiveBlocks:nonzero,zeroMarkedEndpoints:zeroEnds,shortQEndpoints:shortEnds,recoveryFrames:1500,shortECases:short,tailECases:tail,intermediateDCases:dCases,maxD,maxPrimitiveCost:String(largest)};
}

if(require.main===module)console.log(JSON.stringify(selftest()));
module.exports={capacity,maxRegular,carryBlock,regularStep,frameParts,normalize,recover,selftest};
