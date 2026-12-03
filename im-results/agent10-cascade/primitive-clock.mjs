// Exact paper-clock evaluator and independent direct-tape / slow-reset regressions.
import assert from "node:assert/strict";
const tm=[["1RB","0LF"],["1LC","1RA"],["0RE","0RD"],["---","1LE"],["1LF","1RC"],["1LC","1LA"]];
export function exact(a,b){
  a=BigInt(a);b=BigInt(b);assert(a>=0n&&b>=1n);
  if(b===1n)return [2n,2n*a+2n,6n*a+21n];
  if(b===2n)return [null,null,2n*a+2n];
  let q=(b-1n)/2n;if(q>a)q=a;
  let r=a-q,n=2n*q,p=b-2n*q,c=2n*a+5n+4n*q*q+2n*q;
  if(r>0n&&p===2n){c+=4n*n+6n;n++;p=1n;r--}
  if(r>0n){assert.equal(p,1n);let s=r/2n,e=r%2n;
    c+=8n*s*n+12n*s*s+8n*s;n+=3n*s;
    if(e){c+=4n*n+10n;n++;p=3n}}
  c+=4n*n+(p===1n?11n:7n);
  return p===1n?[n+1n,3n,c]:p===2n?[n+1n,1n,c]:[n+2n,p-2n,c]
}
function direct(a,b){
  const t=new Set;for(let i=0;i<a;i++)t.add(2*i);for(let i=0;i<b;i++)t.add(2*a+i);
  let s=4,h=0,steps=0;const [aa,bb,c]=exact(a,b);
  for(;steps<Number(c);steps++){let op=tm[s][+t.has(h)];assert.notEqual(op,"---");
    if(op[0]==="1")t.add(h);else t.delete(h);h+=op[1]==="R"?1:-1;s=op.charCodeAt(2)-65}
  if(aa===null){assert.equal(tm[s][+t.has(h)],"---");return}
  assert.equal(s,4);assert.equal(t.size,Number(aa+bb));
  for(let i=0;i<Number(aa);i++)assert(t.has(h+2*i));
  for(let i=0;i<Number(bb);i++)assert(t.has(h+2*Number(aa)+i))
}
export function level(h){let k=0n;while(h+k+5n>=8n*(1n<<k))k++;return k}
export function reset(h){
  let k=level(h),p=1n<<k,c=6n*h+21n+64n*(p*p-1n)/3n-16n*(p-1n)+4n*k,
      A=4n*p-2n,B=2n*h+2n*k+10n-8n*p;
  let [aa,bb,cc]=exact(A,B);c+=cc;
  if(aa===null)return [null,c+1n,k,0n];
  if(bb===1n)return [aa,c,k,0n];
  assert.equal(bb,3n);let q0=aa+3n,q=q0;
  while(q%2n===0n)q=3n*q/2n;
  assert.equal((27n*q*q-12n*q0*q0)%5n,0n);
  c+=(27n*q*q-12n*q0*q0)/5n-12n*q+8n*q0-3n;
  return [(3n*q-5n)/2n,c,k,1n]
}
function slowReset(h){
  let a=h,b=1n,c=0n;
  for(let i=0;i<10000;i++){let [aa,bb,cc]=exact(a,b);c+=cc;
    if(aa===null)return [null,c+1n];a=aa;b=bb;if(b===1n)return [a,c]}
  throw Error("loop")
}
let cases=0;for(let a=0;a<50;a++)for(let b=1;b<120;b++){direct(a,b);cases++}
let resetCases=0;for(let h=0n;h<20000n;h++){
  let [u,c]=reset(h),[v,d]=slowReset(h);assert.equal(u,v);assert.equal(c,d);resetCases++}
let rays=0;for(let N=5n;N<=80n;N++){
  let p=1n<<N,C=2n*N+3n,m=0n;while((C<<(m+1n))<=p)m++;
  if(!m)continue;let h=4n*p+N-1n-(C<<m),cost=0n;
  for(let j=0n;j<m;j++){let [u,c,k]=reset(h);assert.equal(k,N-1n);assert.notEqual(u,null);cost+=c;h=u}
  assert.equal(h,4n*p-N-4n);assert(cost>=3n*m*p*p);rays++}
let h=2n,total=19n;for(let i=0;i<1000;i++){
  let [u,c]=reset(h);total+=c;assert.notEqual(u,null);h=u}
console.log({cases,resetCases,rays,rootResets:1000,rootLevel:String(level(h)),scoreBits:total.toString(2).length});
