// Exact prepared-entry primary-restart regression. Node.js, no dependencies.
function run(limit=384,maxS=9){
 const pow=(p,e)=>BigInt(p)**BigInt(e),p2=e=>1n<<BigInt(e),v=k=>BigInt(2*k+5),G=k=>8n*p2(k)-BigInt(2*k+3),Q=k=>16n*p2(k)+v(k);
 function ord2(x){if(x===0n)throw Error("zero");if(x<0n)x=-x;let r=0;while(!(x&1n)){x>>=1n;r++}return r}
 function lev(x){let k=Math.max(0,x.toString(2).length-4);while(k>0&&x<G(k))k--;while(x>=G(k+1))k++;return k}
 function oddExit(x,k){if(x===G(k))return {kind:"fatal"};const Z=Q(k)-x,w=ord2(Z),D=Z>>BigInt(w);if(D<=v(k))return {kind:"even"};const P=(Q(k)-D)/2n,t=ord2(P),y=pow(3,t+1)*(P>>BigInt(t));return {kind:"odd",x:y,k:lev(y),w,t,D}}
 function params(s){const C=pow(3,s+2),Delta=C.toString(2).length-1-s-2,M=p2(Delta+s+3);return {C,Delta,M}}
 function predicted(J,delta){let d=BigInt(delta),m=ord2(d),c=BigInt(J)+(5n-(d>>BigInt(m)))/2n,s=ord2(c),u=c>>BigInt(s),{C,Delta,M}=params(s);if(m!==0)return null;let V=BigInt(2*(J+Delta)+5);if(s>=1&&u===1n&&V===C/3n&&M>4n*V)return {kind:"first",t:1,s,u:Number(u)};if([1n,3n,5n].includes(u)&&V+8n===u*C&&5n*M-3n*C>V+2n)return {kind:"second",t:u===3n?ord2(C-1n):0,s,u:Number(u)};return null}
 function actual(J,delta){
  let x=8n*p2(J)+v(J)-2n*BigInt(delta),e=oddExit(x,J);if(e.kind==="fatal")return null;if(e.kind!=="odd")throw Error("first not odd");
  let m=ord2(BigInt(delta)),c=BigInt(J)+(5n-(BigInt(delta)>>BigInt(m)))/2n,s=ord2(c),u=c>>BigInt(s),a=J+1-m-s,C=pow(3,s+1)*(p2(m+2)-1n),b=pow(3,s+1)*u;
  if(e.x!==p2(a)*C+b)throw Error("first decomposition");
  let n=oddExit(e.x,e.k);if(n.kind!=="odd")return null;if(b===v(e.k)){if(n.w!==a)throw Error("first depth");return {kind:"first",t:n.t,s,u:Number(u)}}
  const h=n.w+n.t+1;if(h>=a)throw Error("unexpected initial precision exhaustion");const T=(p2(n.w)-1n)*v(e.k)+b;if(T%p2(h)!==0n)throw Error("ordinary divisibility");
  let b1=pow(3,n.t+1)*(T/p2(h));let f=oddExit(n.x,n.k);if(f.kind!=="odd"||b1!==v(n.k))return null;if(f.w!==a-h)throw Error("second depth");return {kind:"second",t:f.t,s,u:Number(u)}
 }
 let counts={entries:0,first:0,second:0,candidateEntries:0},examples=[];
 function check(J,d,tag){let x=actual(J,d),y=predicted(J,d);if(JSON.stringify(x)!==JSON.stringify(y))throw Error(JSON.stringify({J,d,x,y}));counts[tag]++;if(x){counts[x.kind]++;if(examples.length<25||tag==="candidateEntries")examples.push({J,delta:d,...x})}}
 for(let J=32;J<=limit;J++)for(let d=J+3;d<=2*J+4;d++)check(J,d,"entries");
 for(let s=0;s<=maxS;s++){const {C,Delta}=params(s);for(let u of [1n,3n,5n]){let J=Number((u*C-2n*BigInt(Delta)-13n)/2n);if(J>=32){let d=2*J+5-Number(p2(s+1)*u);if(d>=J+3&&d<=2*J+4)check(J,d,"candidateEntries")}}let J=Number((C/3n-2n*BigInt(Delta)-5n)/2n);if(J>=32){let d=2*J+5-Number(p2(s+1));if(d>=J+3&&d<=2*J+4)check(J,d,"candidateEntries")}}
 return {counts,examples}
}
console.log(JSON.stringify(run(Number(process.argv[2]??384),Number(process.argv[3]??9)),null,2));
