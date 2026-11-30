// #560 exact marked-reservoir quotient and balanced affine orbit engine.
// Mathematical derivation: README.md. All source paths are positive.
"use strict";
function reservoirEngine(opts={}) {
 const cache=new Map(),plans=new Map(),powers=new Map([[0,1n],[1,3n]]);
 const stats={prefixClasses:0,unitClasses:0,oddStarts:0,oddMaxTail:0,maxTail:0,adds:0,multiplications:0};
 function prefix(input,limit=opts.prefixLimit??100000){
  let mode="a",L=[],R=[],seen=new Set();
  const key=x=>Array.isArray(x)?x.join(","):String(x);
  const push=(S,x,k=1n)=>{if(k<=0n)return;if(S.length&&key(S[0][0])===key(x))S[0][1]+=k;else S.unshift([x,k])};
  function pop(S){let x=S[0][0];if(--S[0][1]===0n)S.shift();return x}
  function add(S,d){if(S.length){let x=pop(S);push(S,x+d)}}
  function unpack(S){let a=[];for(const [x,k] of S){if(k>100000n)throw Error("finite prefix expansion too large");for(let j=0n;j<k;j++)a.push(x)}return a}
  for(let i=input.length-1;i>=0;i--)push(L,BigInt(input[i]));push(R,[0n,1n]);
  for(let s=0;s<limit;s++){
   // R denotes only the finite prefix of an untouched (0,0)^j reservoir.
   if(!R.length){
    if(mode==="b"){if(!L.length)throw Error("unreachable empty B0 left");const v=pop(L);return {kind:"add",v,tail:unpack(L),s}}
    if(mode==="D"||mode==="d")return {kind:"mul",tail:unpack(L),s};
    throw Error("unreachable reservoir exposure "+mode);
   }
   const id=mode+"|"+L.map(([x,k])=>x+":"+k).join(";")+"|"+R.map(([x,k])=>x+":"+k).join(";");
   if(seen.has(id))return {kind:"loop",s};seen.add(id);
   switch(mode){
    case"a":if(!L.length){L=[[0n,1n]];mode="b"}else if(L[0][0]===0n){let k=L.shift()[1];let[z,o]=pop(R);push(R,[z+k,o])}else{let p=pop(L);push(L,p-1n);push(L,0n);mode="b"}break;
    case"b":{let[z,o]=R[0][0];if(z===0n){let c=R.shift()[1];add(L,c*(o+2n))}else if(z===1n){pop(R);push(L,0n);push(R,[0n,o])}else{pop(R);push(R,[z-2n,o]);mode="C"}}break;
    case"C":case"c":if(!L.length)return {kind:"sink",s};else if(L[0][0]===0n){pop(L);push(R,[0n,mode==="C"?1n:0n]);mode="a"}else if(L[0][0]===1n){if(mode==="C"){push(R,[0n,0n]);mode="D"}else mode="d"}else{let p=pop(L);push(L,p%2n);push(R,[0n,0n],p/2n)}break;
    case"D":{let[z,o]=R[0][0];if(z){pop(R);push(R,[z-1n,o]);mode="c"}else if(o===0n){let c=R.shift()[1];push(L,1n,c)}else{pop(R);push(L,1n);if(o===1n)mode="d";else push(R,[0n,o-2n])}}break;
    case"d":{let[z,o]=R[0][0];if(z===1n)return {kind:"halt",s};else if(z>=2n){pop(R);push(R,[z-2n,o]);push(R,[1n,0n]);mode="a"}else if(o===0n){let c=R.shift()[1];push(L,1n,c)}else{pop(R);push(L,1n);push(R,[0n,o-1n]);mode="D"}}break;
   }
  }
  return {kind:"unknown",limit};
 }
 function getPrefix(T){const key=T.join(",");let q=cache.get(key);if(!q){q=prefix(T);cache.set(key,q);stats.prefixClasses++}return q}
 function plan(T0){
  const k0=T0.join(",");let saved=plans.get(k0);if(saved)return saved;
  let T=T0,v=0n,adds=0,seen=new Set(),odd=false,q;
  for(;;){
   if(v&1n){odd=true;q={kind:"mul",tail:T};break}
   const key=T.join(",");
   if(seen.has(key)){q={kind:"add-loop"};break}
   seen.add(key);q=getPrefix(T);
   if(q.kind!=="add")break;
   v+=q.v;T=q.tail;adds++;
  }
  let p={kind:q.kind,v,adds,odd,beforeTail:T};
  if(q.kind==="mul"){
   p.edges=[0n,1n].map(r=>{
    const u=(2n*r+v)&3n;
    const c=odd?(u===1n?1n:7n):(u===0n?-8n:-2n);
    const b=(3n*v+c)/2n;
    if((3n*v+c)%2n!==0n||(3n*r+b)%2n!==0n)throw Error("unit parity");
    return {b,tail:(u===0n||u===1n)?[0n,0n,1n,...q.tail]:[0n,0n,...q.tail]};
   });
  }
  plans.set(k0,p);stats.unitClasses++;return p;
 }
 // A direct next-E step, usable independently of the balanced orbit routine.
 function step(n,T){
  n=BigInt(n);if(n<1n)throw Error("positive leading counter required");
  if(n&1n){let r=n&3n;return {kind:"next",n:(3n*n+(r===1n?1n:7n))/2n,tail:r===1n?[0n,0n,1n,...T]:[0n,0n,...T]}}
  let q=getPrefix(T);
  if(q.kind==="add")return {kind:"next",n:n+q.v,tail:q.tail};
  if(q.kind==="mul"){let r=n&3n;return {kind:"next",n:(3n*n+(r===0n?-8n:-2n))/2n,tail:r===0n?[0n,0n,1n,...q.tail]:[0n,0n,...q.tail]}}
  return q;
 }
 function oddReturn(n,T,limit=100000){if(!(n&1n))throw Error("odd input required");for(let j=0;j<limit;j++){let q=step(n,T);if(q.kind!=="next")return q;n=q.n;T=q.tail;if(n&1n)return {kind:"next",n,tail:T}}return {kind:"unknown"}}
 function pow3(h){let p=powers.get(h);if(p!==undefined)return p;let a=Math.floor(h/2);p=pow3(a)*pow3(h-a);powers.set(h,p);return p}
 const low=(x,h)=>x&((1n<<BigInt(h))-1n);
 function advance(h,x,T,B=opts.block??256){
  if(h<=B){let C=0n;
   for(let i=0;i<h;i++){
    const p=plan(T);stats.adds+=p.adds;
    if(p.kind!=="mul")return {C,h:i,T,terminal:p};
    if(p.odd){
     if(stats.oddStarts===opts.stopOdd)return {C,h:i,T,terminal:{...p,kind:"odd-limit"}};
     stats.oddStarts++;stats.oddMaxTail=Math.max(stats.oddMaxTail,p.beforeTail.length);
    }
    const q=p.edges[Number(x&1n)];
    T=q.tail;stats.maxTail=Math.max(stats.maxTail,T.length);
    stats.multiplications++;
    x=(3n*x+q.b)>>1n;
    C=3n*C+(q.b<<BigInt(i));
   }
   return {C,h,T};
  }
  const a=Math.floor(h/2),b=h-a;
  const u=advance(a,low(x,a+1),T,B);if(u.terminal)return u;
  const y=low((pow3(a)*x+u.C)>>BigInt(a),b+1);
  const v=advance(b,y,u.T,B);
  return {C:pow3(v.h)*u.C+(v.C<<BigInt(a)),h:a+v.h,T:v.T,terminal:v.terminal};
 }
 function search(H,seed={n:5n,tail:[]}){
  let n=BigInt(seed.n),T=seed.tail.map(BigInt);
  if(n<1n||!Number.isSafeInteger(H)||H<0)throw Error("invalid input");
  let initial=0;
  if(n&1n){
   if(opts.stopOdd===0)return {h:0,n,tail:T,terminal:{kind:"odd-limit"},stats:{...stats}};
   let q=step(n,T);n=q.n;T=q.tail;stats.oddStarts=1;stats.oddMaxTail=seed.tail.length;stats.maxTail=T.length;initial=1;
  }
  let m=n/2n;
  const a=advance(H,low(m,H+1),T);
  n=2n*((pow3(a.h)*m+a.C)>>BigInt(a.h));
  T=a.T;
  if(a.terminal){n+=a.terminal.v;T=a.terminal.beforeTail}
  return {h:a.h,initial,n,tail:T,terminal:a.terminal,stats:{...stats}};
 }
 return {prefix,plan,step,oddReturn,search,pow3,stats};
}
module.exports={reservoirEngine};
if(require.main===module){
 const H=Number(process.argv[2]??10000000),stopOdd=process.argv[3]===undefined?undefined:Number(process.argv[3]);
 const start=Date.now(),r=reservoirEngine({stopOdd,block:Number(process.argv[4]??512)}).search(H);
 console.log(JSON.stringify({h:r.h,initial:r.initial,ms:Date.now()-start,nBits:r.n.toString(2).length,nMod64:String(r.n&63n),tail:r.tail.map(String),terminal:r.terminal?.kind,stats:r.stats,...(r.terminal?.kind==="halt"?{n:r.n.toString()}: {})},null,2));
}
