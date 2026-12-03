// Exact necessary third-coordinate filter for repeated #746 valuation words.
// See RepeatedGammaDenominator.md. Inputs are exact nonnegative safe integers.
const pow=(x,n)=>x**BigInt(n);
const abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){let t=a%b;a=b;b=t;}return a;}
const lcm=(a,b)=>a/gcd(a,b)*b;
// Largest simultaneous divisor pair with q/gcd(q,H)=r/gcd(r,D).
export function denominatorCaps(C,V,H,D){
 C=BigInt(C);V=abs(BigInt(V));H=BigInt(H);D=BigInt(D);
 if(C<=0n||V<=0n||H<=0n||D<=0n)throw Error("positive denominator caps required");
 const t=gcd(C/gcd(C,H),V/gcd(V,D));
 return {qMax:gcd(C,H*t),rMax:gcd(V,D*t),sharedMax:t};
}
export function gammaFilter(a,base,high,b,q=null,r=null){
 if(!Number.isSafeInteger(b)||b<2||a.length===0||base.length!==a.length||high.length!==a.length)
   throw Error("invalid dimensions");
 for(let j=0;j<a.length;j++){
  if(![a[j],base[j],high[j]].every(Number.isSafeInteger)||a[j]<0||base[j]<0||base[j]+(high[j]>0?1:0)>a[j]||high[j]<0||high[j]>=b)
    throw Error("invalid phase");
 }
 const s=a.reduce((x,y)=>x+y,0),hs=high.reduce((x,y)=>x+y,0),h=hs%b;
 if(s===0||gcd(BigInt(b),BigInt(h))!==1n)return {possible:false,reason:"nonprimitive rotation"};
 const d=base.reduce((x,y)=>x+y,0)+Math.floor(hs/b),D=b*d+h;
 if(![s,D,s+a.length].every(Number.isSafeInteger))throw Error("unsafe exponent");
 const P=pow(2n,s+a.length),R=pow(3n,s),V=P-R,Vb=pow(P,b)-pow(R,b),H=pow(2n,D)-1n;
 const inv=Array.from({length:b},(_,j)=>j).find(j=>(j*h)%b===1);
 let pa=0,ph=0,pd=0,U=0n,J=0n,weights=[],offsets=[];
 for(let j=0;j<a.length;j++){
  const w=pow(3n,s-pa)*pow(2n,pa+j),res=ph%b,ell=(res*inv)%b||b;
  U+=w;J+=w*pow(P,b-ell)*pow(R,ell-1);
  weights.push(w);offsets.push([ph,pd]);pa+=a[j];ph+=high[j];pd+=base[j];
 }
 const Wb=abs(Vb)/gcd(Vb,J),betaDen=abs(V)/gcd(V,U);
 const liftedCap=BigInt(b)*BigInt(D)*H;
 const Q=pow(P,b)*pow(2n,D)-pow(R,b),C=gcd(Q,H*H);
 const {qMax,rMax,sharedMax}=denominatorCaps(C,betaDen,H,D);
 if(r!==null&&BigInt(r)!==betaDen)throw Error("inconsistent beta denominator");
 let possible=liftedCap%Wb===0n&&rMax===betaDen&&qMax>1n&&lcm(qMax,betaDen)%Wb===0n;
 if(q!==null){
   q=BigInt(q);
   if(q<1n)throw Error("nonpositive slope denominator");
   possible=possible&&q>1n&&qMax%q===0n&&
     q/gcd(q,H)===betaDen/gcd(betaDen,BigInt(D))&&lcm(q,betaDen)%Wb===0n;
 }
 return {possible,Wb,J,U,P,R,V,Vb,H,D,h,weights,offsets,baseSum:pd,highSum:ph,betaDen,qMax,rMax,sharedMax};
}
export function algebraRegression(){
 let cases=0,seed=123456789;
 const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
 for(let k=0;k<2000;k++){
  const b=2+rand(19),L=1+rand(12),a=Array.from({length:L},()=>rand(5));
  if(a.every(x=>x===0))a[0]=1;
  const high=a.map(x=>x===0?0:rand(b)),base=a.map(x=>rand(x+1));
  // The algebra identity is independent of physical slope-band feasibility;
  // choose base in the valid nonnegative range without changing the PRNG draw.
  for(let j=0;j<L;j++)if(high[j]>0&&base[j]===a[j])base[j]--;
  const f=gammaFilter(a,base,high,b);
  if(!("J" in f))continue;
  const {P,R,V,Vb,U,J,h,weights,offsets,baseSum,highSum}=f;
  const W=i=>5n*U+2n*weights.reduce((sum,w,j)=>sum+w*BigInt(offsets[j][1]+Math.floor((i+offsets[j][0])/b)),0n);
  const Di=i=>baseSum+Math.floor((i+highSum)/b);
  const forcing=i=>V*W(i)-2n*P*U*BigInt(Di(i));
  function N(i){let z=0n;for(let j=0;j<b;j++)z+=pow(P,j)*pow(R,b-1-j)*forcing((i+j*h)%b);return z;}
  if(N(0)-N(b-1)+2n*U*Vb!==2n*J*V)throw Error("gamma identity mismatch");
  cases++;
 }
 if(cases!==1177)throw Error("unexpected regression count");
 return {cases,failures:0};
}
import {pathToFileURL} from "node:url";
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href)
 console.log(JSON.stringify(algebraRegression(),null,2));
