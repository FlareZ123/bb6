// Exact aggregate certificate for TwoPositiveEqualZeros.md.
// The log interval certificate is shared with two_positive_double.mjs.
const P=n=>1n<<BigInt(n),R=n=>3n**BigInt(n);
function gcd(a,b){while(b){let t=a%b;a=b;b=t;}return a;}
function assert(x,s){if(!x)throw Error(s)}
assert(P(1200)>=P(960)*1200n**15n,"cutoff");
assert(2n*1200n**15n>1201n**15n,"tail");
let aggregates=0,survivors=[];
for(let s=3;s<1200;s++){
 const RS=R(s),dmin=RS.toString(2).length-s,tern=R(Math.ceil(s/2));
 for(let D=dmin;D<=Math.min(s,dmin+1);D++){
  let H=P(D)-1n,H2=H*H,gap=P(s+D);
  for(let w=0;w<=2*D-3;w++){
   aggregates++;
   const Q=P(s+2*w+2+D)-RS,cap=gcd(Q,H2);
   if(cap*cap>gap&&cap>P(w+2)&&cap>tern)survivors.push({s,D,w,cap:cap.toString()});
  }
 }
}
assert(aggregates===1683286&&survivors.length===0,"aggregate census");
console.log(JSON.stringify({cutoff:1200,aggregates,survivors},null,2));
