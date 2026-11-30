// Exact positional normalization and ancestry ledger for F421 paired tertiary head.
// Source arithmetic: F421PairedProjection.pDrain/pStep/zeroHead.
// Run: node tertiary_normalized.js
const assert=require("node:assert/strict");
// Row i stores u=2^i*w, q=4*2^i*v-c, c=positive ancestry count.
function normalizedStep(xs,zero=false){
  let f=1n,g=1n,j=1n,ra=0n,rb=0n,ca=0n,cb=0n,out=[];
  for(const {w,v,c} of xs){
    assert(w>=2n);
    let va=f*(v+2n)+ra;
    if(w===2n){ra=va;ca+=c;f*=2n;continue}
    let wa=f*(w-2n),an=c+ca;ra=0n;ca=0n;
    if(zero){out.push({w:wa+1n,v:va-2n,c:an});continue}
    if(wa===1n||wa===2n&&g===j){
      rb=g*(va+wa)+rb;cb+=an;g*=2n;if(wa===2n)j*=2n;continue
    }
    let wb=g*wa-g-j+1n,vb=g*va+g+j+rb-2n;
    assert(wb>=2n&&vb>=0n);
    out.push({w:wb,v:vb,c:an+cb});rb=0n;cb=0n;
  }
  if(zero)out.push({w:1n+2n*f,v:4n*f-2n+ra,c:1n+ca});
  else out.push({w:1n+2n*f*g+g+j,v:4n*f*g+g+j-2n+g*ra+rb,c:1n+ca+cb});
  return out;
}
function scaled(xs){let s=1n;return xs.map(({w,v,c})=>{let y={u:s*w,q:4n*s*v-c};s*=2n;return y})}
// Independent direct transcription of the physical paired recurrence.
function pDrain(xs){let H=2n,r=0n,out=[];for(let x of xs){if(x.u<=H){H+=x.u;r+=x.q+4n*x.u}else{out.push({u:x.u-H,q:x.q+4n*H+r});H*=2n;r=0n}}return {xs:out,H,r}}
function pStep(xs,zero=false){let a=8n*(1n<<BigInt(xs.length))-1n,A=pDrain(xs),B=zero?null:pDrain(A.xs),D=B||A,H=A.H+(B?B.H:0n),r=A.r+(B?B.r:0n),s=1n;let out=D.xs.map(x=>{let y={u:x.u+s,q:x.q>=8n*s?x.q-8n*s:0n};s*=2n;return y});let q=a+4n*H+r-8n*s;out.push({u:s+H,q:q<0n?0n:q});return out}
function test(){
  let xs=[{w:5n,v:4n,c:1n}],p=scaled(xs),maxW=0,maxV=0,maxC=0,maxlen=0,n=5000;
  for(let i=0;i<=n;i++){
    let s=normalizedStep(xs),z=normalizedStep(xs,true);
    assert.deepEqual(scaled(s),pStep(p));assert.deepEqual(scaled(z),pStep(p,true));
    assert(s.reduce((t,x)=>t+x.c,0n)===BigInt(i+2));
    assert(z.reduce((t,x)=>t+x.c,0n)===BigInt(i+2));
    for(const x of s){assert(x.w>=2n&&x.c>0n&&x.v>=4n*x.c);
      maxW=Math.max(maxW,x.w.toString(2).length);maxV=Math.max(maxV,x.v.toString(2).length);maxC=Math.max(maxC,x.c.toString(2).length)}
    for(const x of z)assert(x.v>=2n*x.c);
    maxlen=Math.max(maxlen,s.length);xs=s;p=scaled(xs)
  }
  console.log(JSON.stringify({positiveSteps:n+1,zeroCrossings:n+1,maxlen,maxW,maxV,maxC}));
}
if(require.main===module)test();
module.exports={normalizedStep,scaled,pDrain,pStep,test};
