// Complete all-index direct-fatal certificate for gap g<=12, conditional
// only on the stated real logarithmic-form theorem. No floating-point logs.
const S=10n**100n, M=10n**16n, NTERMS=120;
const assert=(p,msg)=>{if(!p)throw Error(msg)};
const abs=x=>x<0n?-x:x;
const ceil=(a,b)=>(a+b-1n)/b;
const max=(a,b)=>a>b?a:b;
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
assert(3n**241n>3n*S,"series tail");
function lnRat(a,b){
  assert(b>0n&&b<=a&&a<=2n*b,"ratio");
  const u=a-b,v=a+b;let p=S*u/v,sum=0n;
  for(let i=0;i<NTERMS;i++){sum+=p/BigInt(2*i+1);p=p*u*u/(v*v)}
  return [2n*sum,2n*sum+1000n]
}
const l2=lnRat(2n,1n);
function lg(d){
  const e=BigInt(d.toString(2).length-1),p=1n<<e;
  const [a,b]=lnRat(d,p);
  return [e*S+a*S/l2[1],e*S+ceil(b*S,l2[0])]
}
const [aL,aU]=lg(3n);
const pairs=[
  [206745572560704147n,130441933147714940n],
  [423372672964960618n,267118416222671843n],
  [630118245525664765n,397560349370386783n],
  [6724555128221608268n,4242721909926539673n]
].map(([p,q])=>({p,q,err:max(abs(q*aL-p*S),abs(q*aU-p*S))}));
for(const z of pairs)assert(z.q<5n*10n**18n,"q cap");
const first=pairs[0];
assert(gcd(first.p,first.q)===1n&&first.q>M+20n&&
  (M+20n)*first.err<S/2n,"homogeneous approximation");
assert(8n*100n*(5n*10n**18n)*10n**6n<2n**100n,"N cutoff");
function lowNorm(l,u){
  if(l/S!==u/S)return 0n;
  const r=l%S,s=u%S;return r<S-s?r:S-s
}
const hist=Array(4).fill(0),pure=[];let count=0,minEps=S;
for(let g=0;g<=12;g++){
  const p=1n<<BigInt(g);
  for(let d=6n*p+1n;d<8n*p;d+=2n){
    count++;let e=d,j=0;while(e%3n===0n){e/=3n;j++}
    if(e===1n){assert(j<20,"power-three exponent");pure.push(String(d));continue}
    const [l,u]=lg(d);let ok=false;
    for(let i=0;i<pairs.length;i++){
      const z=pairs[i],eps=lowNorm(z.q*l,z.q*u)-M*z.err;
      if(eps>S/10n**6n){hist[i]++;if(eps<minEps)minEps=eps;ok=true;break}
    }
    assert(ok,"no certified pair for d="+d)
  }
}
assert(count===8191&&pure.join(",")==="27,243,6561"&&
  hist.join(",")==="7728,441,15,4","coefficient roster");
const hits=[];
for(let N=3;N<100;N++){
  const L=N-3,X=(1n<<BigInt(N))-BigInt(2*N-3);let d=X;
  for(let T=1;d%3n===0n;T++){
    d/=3n;
    for(let g=0;g<=12;g++){
      const p=1n<<BigInt(g),k=T-1+g,t=T-1;
      if(k>=L||d<6n*p+1n||d>8n*p-1n)continue;
      const h=(d<<BigInt(t+1))-(8n<<BigInt(k))-BigInt(k+5);
      assert(h>=(4n<<BigInt(k))-BigInt(k+4)&&
        h<=(8n<<BigInt(k))-BigInt(k+6),"source band");
      hits.push({k,t,d:String(d),L})
    }
  }
}
assert(JSON.stringify(hits)===JSON.stringify([
  {k:2,t:1,d:"13",L:4},{k:3,t:1,d:"27",L:5}
]),"unexpected solutions");
console.log(JSON.stringify({count,pure,hist,minEpsScaled:String(minEps),hits},null,2));
