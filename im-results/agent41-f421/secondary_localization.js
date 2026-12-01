// Exact affine tail checker for F421 flexible secondary cycles.
// Coordinates are A*B + R; B=2^(number of protected far rows).
// Run: node secondary_localization.js [number of small tertiary endpoints].
const {simpleStep}=require("./tertiary_prefix_events.js");
function sign(x){return x<0n?-1:x>0n?1:0}
const add=(x,y)=>[x[0]+y[0],x[1]+y[1]];
const sub=(x,y)=>[x[0]-y[0],x[1]-y[1]];
const twice=x=>[2n*x[0],2n*x[1]];
const val=(x,B)=>x[0]*B+x[1];
// In lower-bound mode return null if the sign is not constant on [Bmin,infinity).
function cmp(x,y,Bmin,exact=false){
 const [a,r]=sub(x,y),s=sign(a*Bmin+r);
 return exact||a===0n||s===sign(a)?s:null;
}
function affineTail(rows,K,Bmin,exact=false){
 if(Bmin<4n||Bmin%2n!==0n)throw Error("even base >=4 required");
 let p=rows.map(({v,c},j)=>[ (1n<<BigInt(j))*v,1n-c ]);
 for(let k=0;k<K;k++){
   let H=[2n,0n],out=[];
   for(let i=0;i<p.length;i++){
     const x=p[i],z=cmp(x,H,Bmin,exact);
     if(z===null)return {kind:"ambiguous",k,i,test:"threshold",x,H};
     if(z<=0){
       if(x[1]%2n!==0n)return {kind:"odd-terminal",k,i,x,H};
       H=add(H,x);
     }else{
       const y=sub(x,H),q=cmp(y,[0n,3n],Bmin,exact);
       if(q===null)return {kind:"ambiguous",k,i,test:"survivor",x,H};
       if(q<0)return {kind:"short-survivor",k,i,x,H};
       out.push(y);H=twice(H);
     }
   }
   out.push(add([2n<<BigInt(p.length),0n],H));
   p=out;
 }
 return {kind:"safe",k:K,p};
}
function full(P,K,protectedLen=0){
 let p=P.slice();
 for(let k=0;k<K;k++){
   let H=2n,out=[];
   for(let i=0;i<p.length;i++){
     const x=p[i];
     if(x<=H){
       if(i<protectedLen)throw Error("protected row deleted");
       if(x%2n!==0n)return {kind:"odd-terminal",k,i:i-protectedLen,x,H};
       H+=x;
     }else{
       if(x-H<3n)return {kind:"short-survivor",k,i:i-protectedLen,x,H};
       out.push(x-H);H*=2n;
     }
   }
   out.push((2n<<BigInt(p.length))+H);p=out;
 }
 return {kind:"safe",k:K,p:p.slice(protectedLen)};
}
function endpoint(rows,t){
 const S=BigInt(t),M=2n*(S+1n);
 return [38n*M-2n+2n*S,20n*M-4n+4n*S,
 ...rows.map(({v,c},j)=>(4n<<BigInt(j))*v+1n-c)];
}
function checkAge(rows,t,zero=false){
 for(const [j,x] of rows.entries()){
   if(zero&&j===rows.length-1){if(x.id!==t+1||x.c!==1n||x.v<2n)throw Error("zero birth");continue}
   if(x.v<14n*(x.c-1n)+4n+2n*BigInt(t-x.id))throw Error("age credit");
 }
}
function test(N=2048){
 let rows=[{id:0,w:5n,v:4n,c:1n}],cases=0,bad=0,ambiguous=0,sharp=null;
 for(let t=0;t<=N;t++){
   checkAge(rows,t);
   const z=simpleStep(rows,t+1,true);checkAge(z,t,true);
   const ps=endpoint(z,t);
   const K=Math.min(2*t+1,8+(t*13%25));
   let cut=0;while(cut<z.length&&z[cut].id<=t-K+1)cut++;
   const prefixLen=2+cut,B=1n<<BigInt(prefixLen),tail=z.slice(cut);
   if(tail.length>K)throw Error("localization width");
   const u=full(ps,K,prefixLen),a=affineTail(tail,K,B,true);
   if(a.kind!==u.kind||a.k!==u.k||a.i!==u.i)throw Error("localized decision mismatch");
   if(a.kind==="safe"){
     if(a.p.length!==u.p.length||a.p.some((x,i)=>val(x,B)!==u.p[i]))throw Error("localized endpoint mismatch");
   }else{bad++;if(val(a.x,B)!==u.x||val(a.H,B)!==u.H)throw Error("localized obstruction mismatch")}
   const symbolic=affineTail(tail,K,4n);
   if(symbolic.kind==="ambiguous")ambiguous++;
   else if(symbolic.kind!==a.kind||symbolic.k!==a.k||symbolic.i!==a.i)throw Error("false symbolic decision");
   const safe=full(ps,Math.min(8,2*t+1));
   if(safe.kind!=="safe")throw Error("eight-cycle bound");
   if(t===511){const f=full(ps,9);if(f.kind!=="odd-terminal"||f.k!==8)throw Error("sharp example");
     sharp={t,kind:f.kind,k:f.k,i:f.i,thresholdBits:f.H.toString(2).length,xMinusH:String(f.x-f.H)};}
   cases++;rows=simpleStep(rows,t+1);
 }
 return {endpoints:cases,localizedComparisons:cases,obstructions:bad,symbolicAmbiguities:ambiguous,sharp};
}
if(require.main===module)console.log(JSON.stringify(test(Number(process.argv[2]||2048))));
module.exports={affineTail,full,endpoint,checkAge,test};
