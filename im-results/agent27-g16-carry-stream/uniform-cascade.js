"use strict";
// G16 as a fixed semi-infinite zero-padded cascade.
// Uniform local rule on nonnegative digits, including virgin zero layers.
// Signal convention: {kind:"carry",c} where c is source r/2, or add(a).
function carry(x,c){
 const u=x+c;
 if(u<0n)throw Error("negative local sum");
 if(u===0n)return {hit:true};
 if(u&1n)return {x:(u+7n)/2n,signal:{kind:"add",a:(u+1n)/2n}};
 return {x:u/2n+1n,signal:{kind:"carry",c:u/2n-1n}};
}
function uniform(a){
 const b=a.slice();let c=4n,i=0,firstNew=null;
 for(;;i++){
   const x=i<b.length?b[i]:0n;
   const r=carry(x,c);
   if(i>=a.length-1&&firstNew===null)firstNew=x+c+2n;
   if(r.hit)return {hit:true,Q:firstNew,layer:i,b};
   b[i]=r.x;
   if(r.signal.kind==="add"){
     const next=i+1<b.length?b[i+1]:0n;
     b[i+1]=next+r.signal.a;
     return {hit:false,b,Q:firstNew,layer:i};
   }
   c=r.signal.c;
 }
}
function suffix(a){
 let z=0n,b=Array(a.length);
 for(let i=a.length-1;i>=0;i--){z+=a[i];b[i]=z;}
 return b;
}
function digits(b){return b.map((x,i)=>x-(b[i+1]||0n));}
// Equivalent cumulative-mass cascade. The only stopping rule is odd parity.
// On the zero-carry hit boundary an even update creates adjacent masses 4,3;
// the next virgin update sees 3+0 odd and would leave 0. Detect before that.
function massStep(s){
 let b=s.slice();b[0]+=8n;
 for(let i=0;;i++){
   const u=b[i],v=i+1<b.length?b[i+1]:0n;
   const e=(u+v)&1n;
   // x+c = u-v-4, so this is exactly the zero-carry hit.
   if(u===4n&&v===0n)return {hit:true,b,layer:i};
   if(u+v<3n)throw Error("invalid mass update");
   const w=(u+v+2n-5n*e)/2n;
   b[i+1]=w;
   if(e){while(b.length&&b.at(-1)===0n)b.pop();return {hit:false,b,layer:i};}
 }
}
function test(forward,max=10,steps=30000){
 const key=a=>a.join(",");let cases=0,hits=0,events=0;
 function check(a){
  const f=forward(a),u=uniform(a),m=massStep(suffix(a));
  if(f.hit!==u.hit||f.hit!==m.hit)throw Error("hit disagreement "+key(a));
  if(f.hit){hits++;if(f.Q!==u.Q)throw Error("Q disagreement");}
  else {
    if(key(f.b)!==key(u.b)||key(f.b)!==key(digits(m.b)))throw Error("state disagreement "+key(a));
    if(f.Q!==undefined){events++;if(f.Q!==u.Q)throw Error("event disagreement");}
    else if(u.Q!==null)throw Error("spurious event");
  }
  cases++;
  return f;
 }
 function gen(a,m){if(a.length===m){check(a);return;}for(let x=a.length===m-1?1:2;x<=max;x++)gen([...a,BigInt(x)],m);}
 for(let m=2;m<=5;m++)gen([],m);
 let a=[9n,10n],rootEvents=0,rootHit=false;
 for(let t=0;t<steps;t++){
  const f=check(a);
  if(f.hit){rootHit=true;break;}
  if(f.Q!==undefined)rootEvents++;
  a=f.b;
 }
 return {cases,hits,events,steps,rootEvents,rootHit};
}
if(require.main===module)console.log(JSON.stringify(test(require("./inverse.js").forward,Number(process.argv[2]||10),Number(process.argv[3]||30000))));
module.exports={carry,uniform,suffix,digits,massStep,test};
