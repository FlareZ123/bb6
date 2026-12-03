// Exact finite certificate for TwoPositiveDouble.md.
const p=206745572560704147n,q0=130441933147714940n,M=10n**16n;
const P=n=>1n<<BigInt(n),R=n=>3n**BigInt(n),abs=x=>x<0n?-x:x;
function gcd(a,b){while(b){let t=a%b;a=b;b=t;}return a;}
function assert(x,s){if(!x)throw Error(s)}
const S=10n**100n;
function logInterval(a,b){
 let znum=a-b,zden=a+b,pow=S*znum/zden,z2num=znum*znum,z2den=zden*zden,sum=0n;
 for(let i=0;i<120;i++){sum+=2n*(pow/BigInt(2*i+1));pow=pow*z2num/z2den}
 return [sum,sum+1000n];
}
let [l2,u2]=logInterval(2n,1n),[l15,u15]=logInterval(3n,2n);
let lo=S+S*l15/u2,hi=S+(S*u15+l2-1n)/l2;
let e1=q0*lo-p*S,e2=q0*hi-p*S;
let err=abs(e1)>abs(e2)?abs(e1):abs(e2);
assert(gcd(p,q0)===1n && q0>M && q0<P(57) && 2n*M*err<S,"approximant");
assert(1024n**512n >=729n**512n*P(194)*512n**3n,"cutoff");
assert(1024n*512n**3n>729n*513n**3n,"tail");
let aggregates=0,survivors=[];
for(let s=2;s<512;s++){
 const A=2*s,RA=R(A),dmin=RA.toString(2).length-A;
 for(let D=dmin;D<=Math.min(A,dmin+3);D++){
  if(D%2===0)continue;
  const d=(D-1)/2,H=P(D)-1n,H2=H*H,Zmax=3*d-s-2;
  for(let Z=0;Z<=Zmax;Z++){
   let L0=Z+2,L=2*L0,B=s+L0+d;
   aggregates++;
   const Q=P(A+L+D)-RA,cap=gcd(Q,H2);
   if(cap>P(B+1))survivors.push({s,D,Z,cap:cap.toString()});
  }
 }
}
assert(aggregates===197998 && survivors.length===0,"aggregate census");
console.log(JSON.stringify({approximant:{p:p.toString(),q:q0.toString(),scale:S.toString(),alphaLower:lo.toString(),alphaUpper:hi.toString()},cutoff:512,aggregates,survivors},null,2));
