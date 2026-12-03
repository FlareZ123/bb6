// Exact integer certificate for OneSplitRepeat.md.
const P=n=>1n<<BigInt(n),R=n=>3n**BigInt(n);
function gcd(a,b){while(b){let t=a%b;a=b;b=t;}return a;}
function assert(x,s){if(!x)throw Error(s)}
assert(P(128)>2304n**5n*64n**5n,"cutoff");
assert(4n*64n**5n>65n**5n,"tail");
let aggregates=0,survivors=[];
for(let s=1;s<64;s++){
 let A=3*s,RA=R(A),RS=R(s),dmin=RA.toString(2).length-A;
 for(let L0=1;5*L0<s+5;L0++){
  let S=s+L0,P0=P(S);if(P0>=RS)continue;
  for(let D=dmin;D<=Math.min(A,dmin+3*L0-1);D++){
   let d=Math.floor(D/3),h=D%3;if(h===0)continue;
   let B=S+d,H=P(D)-1n,Q=P(3*S+D)-RA;
   aggregates++;
   let cap=gcd(Q,H*H),low=P(2*B+h-1);
   if(cap>low&&cap>RS*RS)survivors.push({s,L0,D,cap:cap.toString()});
  }
 }
}
assert(aggregates===4184&&survivors.length===0,"aggregate census");
console.log(JSON.stringify({cutoff:64,aggregates,survivors},null,2));
