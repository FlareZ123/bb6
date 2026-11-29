// Exact prepared-state primary/secondary resonance family, no blank-root claim.
// node resonance_streak_family.mjs
function G(k){return (8n<<BigInt(k))-2n*BigInt(k)-3n}
function v2(x){if(x===0n)throw Error("v2(0)");let j=0;while(x%2n===0n){x/=2n;j++}return j}
function level(x){let k=x.toString(2).length-4;while(G(k+1)<=x)k++;while(G(k)>x)k--;return k}
function check(b,msg){if(!b)throw Error(msg)}
function odd(k,x){
  const p=1n<<BigInt(k),v=2n*BigInt(k)+5n;
  check(G(k)<=x&&x<G(k+1),"entry band");
  const D0=(16n*p+v-x)/2n,m=v2(D0),D=D0>>BigInt(m);
  check(D>=v+2n,"odd branch");
  const P=(16n*p+v-D)/2n,t=v2(P);
  check(6n*p+1n<=P&&P<=8n*p-1n,"parameter band");
  const y=3n**BigInt(t+1)*(P>>BigInt(t)),L=level(y);
  check(L>k,"strict level increase");
  return {m,t,y,L};
}
let count=0;const examples=[];
for(let k=32;k<=1024;k+=3)for(let w=2;w<=20;w+=2){
  if(w%6===0)continue;
  const K=BigInt(k),v=2n*K+5n,vp=v+2n;
  const q=((1n<<BigInt(w))-1n)*vp/3n,D=v+2n*q;
  let e=1;while((1n<<BigInt(e))<2n*D||(1n<<BigInt(e))%3n!==D%3n)e++;
  const a=k+4-e;if(a<2||w>k+1)continue;
  const M=1n<<BigInt(e),C=M-D,Q=1n<<BigInt(a),x=Q*C+v;
  // Restrict to large-index inequalities sufficient for the paper family.
  if((v+1n)*(2n*v)>=Q||q>=(1n<<BigInt(k)))continue;
  const f=odd(k,x),g=odd(f.L,f.y);
  const expected=3n**BigInt(k+3-w)*((1n<<BigInt(w+2))-1n);
  check(C%6n===3n&&f.t===0&&f.m===a-1&&f.L===k+1,"primary");
  check(f.y===(24n<<BigInt(k))-((1n<<BigInt(w))-1n)*vp,"signed child");
  check(g.m===w-1&&g.t===k+2-w&&g.y===expected,"secondary");
  count++;
  if(examples.length<5)examples.push({k,w,a,e,C:C.toString(),q:q.toString(),second_t:g.t,second_level:g.L});
}
console.log(JSON.stringify({count,examples},null,2));
