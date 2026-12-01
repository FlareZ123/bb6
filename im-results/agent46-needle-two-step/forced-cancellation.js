// Exact arithmetic reproduction; Node.js 18+.
function main(){
 const mod=(a,m)=>(a%m+m)%m;
 function pow(a,e,m){let x=1n%m;a=mod(a,m);while(e){if(e&1n)x=x*a%m;a=a*a%m;e>>=1n}return x}
 function factors(n){let out=[];for(let p=2n;p*p<=n;p+=(p===2n?1n:2n)){if(n%p)continue;let e=0;while(n%p===0n){n/=p;e++}out.push([p,e])}if(n>1n)out.push([n,1]);return out}
 function order(a,m){let t=m;for(const [p] of factors(m))t=t/p*(p-1n);if(pow(a,t,m)!==1n)throw Error('not a unit');for(const [p] of factors(t))while(t%p===0n&&pow(a,t/p,m)===1n)t/=p;return t}
 const rows=[];
 for(let j=1n;j<=20n;j++){
  const L=(1n<<j)+3n,B=(1n<<j)*(10n-2n*j)+15n,target=mod(-B,L);
  let u=1n,h=0n,hits=[];do{if(u===target)hits.push(h);u=u*9n%L;h++}while(u!==1n);
  const t=order(2n,L),R=(2n*j-5n)*((1n<<(j+1n))+3n),forced=[];
  for(const [p,e] of factors(t)){
   if(p===2n||p===3n)continue;
   if(pow(R,(p-1n)/2n,p)!==1n)forced.push([p,e]);
  }
  let survivors=hits.filter(a=>forced.every(([p,e])=>{let pe=p**BigInt(e);let g=pe,b=h;while(b)[g,b]=[b,g%b];return (2n*a)%g===0n;}));
  // For j=1, direct modulo 40 contradiction described in the proof.
  if(j===1n&&survivors.length){if(h!==2n||survivors.length!==1||survivors[0]!==1n||t!==4n||B!==31n||L!==5n)throw Error('j1 proof data');survivors=[];}
  rows.push({j:Number(j),L:String(L),order9:String(h),classes:hits.map(String),order2:String(t),forced:forced.map(([p,e])=>[String(p),e]),survivors:survivors.map(String)});
 }
 if(rows.some(r=>r.survivors.length))throw Error('unclosed row');
 const r=15n,N=9n**r,a=(N+5n)/2n,n=2n*r*a;
 const T=[],F=[],B=[];
 for(let m=1n;m<=10000n;m++){
  const D=(1n<<m)+3n,C=5n-2n*m;
  if(m<=5000n){let A=pow(2n,a,D),t=pow(A,2n*r,D);if(mod(t+C,D)===0n)T.push(String(m));let P=0n,k=1n;for(let j=0n;j<r;j++){P=mod(A*A%D*P+k*(A-3n),D);k=k*9n%D;}if(mod(A*P+C,D)===0n)F.push(String(m))}
  if(mod(pow(2n,n+3n,11n*D)+47n-22n*m,11n*D)===0n)B.push(String(m));
 }
 return {rows,r15:{N:String(N),a:String(a),n:String(n),terminal:{through:5000,parents:T},feeder:{through:5000,parents:F},index3Child:{through:10000,parents:B}}};
}
console.log(JSON.stringify(main(),null,2));
