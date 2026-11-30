// Exact positional normalization and ancestry ledger for F421 paired tertiary head.
// Source arithmetic: F421PairedProjection.pDrain/pStep/zeroHead.
// Run: node tertiary_normalized.js
const assert=require("node:assert/strict");
function nDrain(xs){
  let f=1n,h=2n,s=1n,r=0n,c=0n,out=[];
  for(const x of xs){
    const v=f*x.w;
    if(v<=h){
      assert(x.w===1n || x.w===2n&&h===2n*f);
      r+=x.q+4n*s*v;c+=x.c;h+=v;f*=2n;
    }else{
      out.push({w:v-h,q:x.q+4n*s*h+r,c:x.c+c});
      s*=2n;r=0n;c=0n;
    }
    assert(f<h && h<=2n*f);
  }
  return {xs:out,H:s*h,h,f,s,r,c};
}
function nStep(xs,zero=false){
  let a=8n*(1n<<BigInt(xs.length))-1n;
  let A=nDrain(xs),B=zero?null:nDrain(A.xs),D=B||A;
  let H=A.H+(B?B.H:0n),r=A.r+(B?B.r:0n),c=A.c+(B?B.c:0n),s=1n;
  let out=D.xs.map(x=>{assert(x.q>=8n*s);let y={w:x.w+1n,q:x.q-8n*s,c:x.c};s*=2n;return y});
  assert(s===D.s && H%s===0n);
  out.push({w:1n+H/s,q:a+4n*H+r-8n*s,c:1n+c});
  return out;
}
function scaled(xs){let s=1n;return xs.map(x=>{let y={u:s*x.w,q:x.q};s*=2n;return y})}
function pDrain(xs){let H=2n,r=0n,out=[];for(let x of xs){if(x.u<=H){H+=x.u;r+=x.q+4n*x.u}else{out.push({u:x.u-H,q:x.q+4n*H+r});H*=2n;r=0n}}return {xs:out,H,r}}
function pStep(xs,zero=false){let a=8n*(1n<<BigInt(xs.length))-1n,A=pDrain(xs),B=zero?null:pDrain(A.xs),D=B||A,H=A.H+(B?B.H:0n),r=A.r+(B?B.r:0n),s=1n;let out=D.xs.map(x=>{let y={u:x.u+s,q:x.q>=8n*s?x.q-8n*s:0n};s*=2n;return y});let q=a+4n*H+r-8n*s;out.push({u:s+H,q:q<0n?0n:q});return out}
function checkLedger(xs,min,expectedCount){let s=1n,c=0n;for(const x of xs){assert(x.w>0n&&x.c>0n);assert((x.q+x.c)%(4n*s)===0n);assert(x.q+x.c>=min*s*x.c);s*=2n;c+=x.c}assert(c===expectedCount)}
function test(){let xs=[{w:5n,q:15n,c:1n}],p=scaled(xs),n=2500,largest=0,maxlen=0;for(let k=0;k<=n;k++){
  checkLedger(xs,16n,BigInt(k+1));
  let z=nStep(xs,true);checkLedger(z,8n,BigInt(k+2));assert.deepEqual(scaled(z),pStep(p,true));
  maxlen=Math.max(maxlen,xs.length);for(const x of xs)largest=Math.max(largest,x.w.toString(2).length);
  let y=nStep(xs);p=pStep(p);assert.deepEqual(scaled(y),p);xs=y;
}
console.log(JSON.stringify({positiveSteps:n+1,zeroCrossings:n+1,maxlen,maxNormalizedBits:largest,finalLen:xs.length}));
}
if(require.main===module)test();
module.exports={nDrain,nStep,scaled,pDrain,pStep,checkLedger,test};
