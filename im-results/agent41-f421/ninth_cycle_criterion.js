// Ninth-cycle exact obstruction criterion on the authentic normalized family.
// Independent direct evaluation of the secondary guard checks the classification.
function eventCount(prev,next){return prev.length+1-next.length}
function classify(t,events,xs){
  if(t<4)throw Error("ninth cycle outside horizon");
  const a=xs.filter(x=>x.w===2n).length;
  return events[t-1]===0&&events[t]===0&&a===1&&events[t-2]>=2;
}
function directNine(t,z){
  const S=BigInt(t);let ps=[78n*S+74n,44n*S+36n,...z.map((x,i)=>(4n<<BigInt(i))*x.v+1n-x.c)];
  for(let k=1;k<=9;k++){
    let H=2n,out=[];
    for(let i=0;i<ps.length;i++){
      const p=ps[i];
      if(p<=H){if(p%2n)return {k,i,p,H,kind:"odd-terminal"};H+=p}
      else {if(p-H<3n)return {k,i,p,H,kind:"short-survivor"};out.push(p-H);H*=2n}
    }
    out.push((2n<<BigInt(ps.length))+H);ps=out;
  }
  return null;
}
function verify(normalizedStep,N=2048){
  let xs=[{w:5n,v:4n,c:1n}],events=[0],failures=[],powerRows=[],weakCases=0,shieldedWeak=0;
  for(let t=0;t<=N;t++){
    if(t>=4){
      const z=normalizedStep(xs,true),a=classify(t,events,xs),b=directNine(t,z),weak=z[z.length-2];
      if(a!==!!b||b&&(b.k!==9||b.kind!=="odd-terminal"||b.p!==b.H-1n||b.i!==z.length))throw Error("classification mismatch "+t+" "+JSON.stringify(b,(k,v)=>typeof v==="bigint"?String(v):v));
      if(weak.c===2n&&weak.v===18n){weakCases++;if(!a)shieldedWeak++}
      if(a)failures.push(t);
      if(((t+1)&t)===0)powerRows.push({exponent:Math.log2(t+1),t,events:events.slice(t-2,t+1),zeroA:xs.filter(x=>x.w===2n).length,failure:a});
    }
    const next=normalizedStep(xs);events.push(eventCount(xs,next));xs=next;
  }
  return {N,cases:N-3,failures:failures.length,firstFailures:failures.slice(0,20),weakCases,shieldedWeak,powerRows};
}
if(typeof module!=="undefined")module.exports={classify,directNine,verify};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(verify(require("./tertiary_normalized.js").normalizedStep,Number(process.argv[2]||2048))));
