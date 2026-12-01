// Exact independent forced-interval versus direct-trajectory census.
// Tests arbitrary odd arithmetic progressions and incomplete valuation words.
const G=k=>(8n<<BigInt(k))-2n*BigInt(k)-3n;
const Q=k=>(16n<<BigInt(k))+2n*BigInt(k)+5n;
const pow2=h=>1n<<BigInt(h);
const pow3=a=>3n**BigInt(a);
const abs=x=>x<0n?-x:x;
function assert(ok,msg){if(!ok)throw Error(msg)}
function level(n,h){
  let k=Math.max(0,n.toString(2).length-4-h);
  while(k>0&&n<(G(k)<<BigInt(h)))--k;
  while(n>=(G(k+1)<<BigInt(h)))++k;
  assert(n>=(G(k)<<BigInt(h)),"invalid level");return k;
}
function step(x,k){
  let y=x+Q(k),a=-1;
  while((y&1n)===0n){y>>=1n;++a}
  assert(a>=0,"odd input required");
  y*=pow3(a);return [y,level(y,0),a];
}
function prefix(x,k,B){
  let b="",H=0,bad=false;
  while(true){
    const [y,j,a]=step(x,k);
    if(x===G(k)||(a===0&&j>k))bad=true;
    if(H===B)break;
    const take=Math.min(B-H,a+1);
    b+="0".repeat(Math.min(take,a));
    if(take===a+1)b+="1";
    if(H+a+1>B){H=B;break}
    H+=a+1;x=y;k=j;
  }
  assert(b.length===B,"prefix length");
  return [b,bad];
}
function word(s){
  const w=[];let z=0;
  for(const c of s){if(c==="0")++z;else{w.push(z);z=0}}
  return [w,z];
}
function partition(k,x0,q,N,w){
  let parts=[{l:0n,r:N,k,P:1n,C:0n,H:0}];
  for(const a of w){
    const next=[];
    for(const z of parts){
      const P=pow3(a)*z.P,C=pow3(a)*(z.C+pow2(z.H)*Q(z.k)),H=z.H+a+1;
      const at=i=>P*(x0+2n*q*i)+C;
      let l=z.l;
      while(l<z.r){
        const j=level(at(l),H);
        let u=l+1n,v=z.r;
        const seam=G(j+1)*pow2(H);
        while(u<v){const m=(u+v)>>1n;if(at(m)<seam)u=m+1n;else v=m}
        next.push({l,r:u,k:j,P,C,H});l=u;
      }
    }
    parts=next;
  }
  assert(parts.length<=w.length+1,"linear itinerary bound");
  return parts;
}
function mod(x,M){const z=x%M;return z<0n?z+M:z}
function inverse(a,M){
  let x=1n;
  // Newton iteration modulo the final dyadic modulus.
  for(let n=1;pow2(n)<M;n*=2)x=mod(x*(2n-a*x),M);
  assert(mod(a*x,M)===1n%M,"odd inverse");return x;
}
function count(parts,x0,q,B){
  const M=pow2(B);let total=0n;
  for(const z of parts){
    const K=z.P*x0+z.C+pow2(z.H)*Q(z.k);
    assert(K%2n===0n,"even congruence numerator");
    const residue=mod(-(K/2n)*inverse(q*z.P,M),M);
    const first=z.l+mod(residue-z.l,M);
    const n=first>=z.r?0n:1n+(z.r-1n-first)/M;
    assert(abs(M*n-(z.r-z.l))<M||M===1n,"interval discrepancy");
    total+=n;
  }
  return total;
}
let samples=0,words=0,intervals=0,cohorts=0,maxParts=0,hazard=0;
for(let k=0;k<=10;++k){
  const bandN=(G(k+1)-G(k))/2n;
  for(const q of [1n,3n,5n,9n,27n]){
    const offset=(BigInt(k)+q/3n)%bandN;
    const startIndex=q===1n?0n:offset/3n;
    const x0=G(k)+2n*startIndex;
    const N=1n+(bandN-1n-startIndex)/q;
    if(N<=0n)continue;
    const B=Math.min(10,Math.max(1,N.toString(2).length+1));
    const counts=new Map();let bad=0;
    for(let i=0n;i<N;++i){
      const [s,h]=prefix(x0+2n*q*i,k,B);
      counts.set(s,(counts.get(s)||0n)+1n);if(h)++bad;
    }
    // Count each of the 2^B strings, including those ending in partial valuation.
    let sum=0n;
    for(let n=0;n<2**B;++n){
      const s=n.toString(2).padStart(B,"0"),[w,t]=word(s);
      const H=w.reduce((x,a)=>x+a+1,0);
      assert(H+t===B,"bit decomposition");
      const p=partition(k,x0,q,N,w),c=count(p,x0,q,B);
      assert(c===(counts.get(s)||0n),"direct/interval mismatch");
      assert(abs(pow2(B)*c-N)<=BigInt(w.length+1)*pow2(B),"word law");
      sum+=c;maxParts=Math.max(maxParts,p.length);intervals+=p.length;++words;
    }
    assert(sum===N,"total mass");
    const bound=BigInt(B+1)*(2n*pow2(B)*q*pow3(B)+BigInt(2*(k+B)+5)*(3n*4n**BigInt(B)-2n*pow3(B)));
    assert(BigInt(bad)*q*pow3(B)<=bound,"hazard budget");
    samples+=Number(N);hazard+=bad;++cohorts;
  }
}
// Sharp real-forced itinerary count: all-zero valuations, a long band.
const k=20,r=12,N=(G(k+1)-G(k))/2n;
const sharp=partition(k,G(k),1n,N,Array(r).fill(0));
assert(sharp.length===r+1,"sharp itinerary construction");
console.log(JSON.stringify({cohorts,samples,words,intervals,maxParts,hazard,sharpParts:sharp.length}));
