// Exact prepared-band valuation-law regression. No external dependencies.
const pow2=n=>1n<<BigInt(n),pow3=n=>3n**BigInt(n);
const gate=k=>8n*pow2(k)-BigInt(2*k+3),seam=k=>16n*pow2(k)+BigInt(2*k+5);
const lev=(num,den=1n,k=0)=>{while(num>=den*gate(k+1))k++;if(num<den*gate(k))throw Error("level floor");return k};
const val=x=>{let a=0;while((x&1n)===0n){x>>=1n;a++}return a};
const inv=(a,m)=>{if(m===1n)return 0n;let x=1n;for(let bits=1;pow2(bits)<m;bits*=2)x=(x*(2n-a*x))%m;return (x%m+m)%m};
const mod=(a,m)=>(a%m+m)%m;
let checked=0,parts=0,maxParts=0,points=0,largestDeviation=0;
function partition(k,word){
 const G=gate(k),N=Number((gate(k+1)-G)/2n);
 let S=[{L:0,R:N,k,P:1n,B:0n,H:0}];
 for(const a of word){
  const next=[];
  for(const z of S){
   const H=z.H+a+1,P=z.P*pow3(a),B=pow3(a)*(z.B+pow2(z.H)*seam(z.k)),den=pow2(H);
   const num=j=>P*(G+2n*BigInt(j))+B;
   let L=z.L;
   while(L<z.R){
    const j=lev(num(L),den,z.k);let lo=L,hi=z.R;
    while(lo<hi){const mid=(lo+hi)>>1;if(num(mid)>=den*gate(j+1))hi=mid;else lo=mid+1}
    if(lo<=L)throw Error("empty part");
    next.push({L,R:lo,k:j,P,B,H});L=lo;
   }
  }
  S=next;
 }
 return S;
}
function exactCount(k,word,S){
 let count=0,G=gate(k);
 for(const z of S){
  const M=pow2(z.H),rhs=M-z.P*G-z.B;
  if((rhs&1n)!==0n)throw Error("parity");
  const residue=mod((rhs/2n)*inv(z.P,M),M);
  const first=BigInt(z.L)+mod(residue-BigInt(z.L),M);
  if(first<BigInt(z.R))count+=Number((BigInt(z.R)-1n-first)/M+1n);
 }
 return count;
}
function* compositions(r,B,p=[]){
 if(!r){yield p;return}
 for(let a=0;a+1<=B-r+1;a++)yield* compositions(r-1,B-a-1,[...p,a]);
}
for(let k=4;k<=12;k++){
 const r=Math.floor(k/2),B=k-1,G=gate(k),N=Number((gate(k+1)-G)/2n),census=new Map();points+=N;
 for(let j=0;j<N;j++){
  let x=G+2n*BigInt(j),K=k,w=[];
  for(let i=0;i<r;i++){const a=val(x+seam(K))-1;w.push(a);x=pow3(a)*(x+seam(K))/pow2(a+1);K=lev(x,1n,K)}
  const key=w.join(",");census.set(key,(census.get(key)||0)+1);
 }
 for(const word of compositions(r,B)){
  const S=partition(k,word),H=word.reduce((s,a)=>s+a+1,0),n=exactCount(k,word,S),actual=census.get(word.join(","))||0;
  if(n!==actual)throw Error("count mismatch "+[k,word,n,actual]);
  const L=1+r*(r+1)/2;
  if(S.length>L)throw Error("partition complexity");
  const d=BigInt(n)*pow2(H)-BigInt(N);
  if((d<0n?-d:d)>BigInt(S.length)*pow2(H))throw Error("discrepancy");
  maxParts=Math.max(maxParts,S.length);largestDeviation=Math.max(largestDeviation,Math.abs(n-N/2**H));checked++;parts+=S.length;
 }
}
console.log(JSON.stringify({checked,parts,maxParts,points,largestDeviation}));
