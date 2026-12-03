// Exact arithmetic certificate for TwoPositiveNearBalancedZeros.md.
// Reuses the rational log-series method, not the previous period census.
const P=n=>1n<<BigInt(n),R=n=>3n**BigInt(n),abs=x=>x<0n?-x:x;
function gcd(a,b){while(b){let t=a%b;a=b;b=t;}return abs(a);}
function powmod(a,e,m){let x=1n;for(;e;e>>=1n){if(e&1n)x=x*a%m;a=a*a%m;}return x;}
function assert(x,s){if(!x)throw Error(s);}
const p=206745572560704147n,q0=130441933147714940n,B=10n**16n,S=10n**100n;
function logInterval(a,b){
 let znum=a-b,zden=a+b,pow=S*znum/zden,z2num=znum*znum,z2den=zden*zden,sum=0n;
 for(let i=0;i<120;i++){sum+=2n*(pow/BigInt(2*i+1));pow=pow*z2num/z2den;}
 return [sum,sum+1000n];
}
let [l2,u2]=logInterval(2n,1n),[l15,u15]=logInterval(3n,2n);
let lo=S+S*l15/u2,hi=S+(S*u15+l2-1n)/l2;
let err=abs(q0*lo-p*S)>abs(q0*hi-p*S)?abs(q0*lo-p*S):abs(q0*hi-p*S);
assert(gcd(p,q0)===1n && q0>B && q0<P(57) && 2n*B*err<S,"approximant");
assert(R(200)<P(317),"lambda upper");
for(let [n,e] of [[19564,16000],[8514,5250]]){
 assert(P(n)>=P(e)*BigInt(n)**250n,"cutoff");
 assert(2n*BigInt(n)**250n>BigInt(n+1)**250n,"tail");
}
let RS=1n,etaChecks=0;
for(let s=1;s<19564;s++){
 RS*=3n;let e=RS.toString(2).length-1;
 for(let n of [e,e+1]){
  let pp=P(n),M=pp>RS?pp:RS,V=abs(pp-RS);
  assert(P(16)*V>M,"eta lower");etaChecks++;
 }
}
let pairs=0,orderSurvivors=[];RS=1n;
for(let s=1;s<8514;s++){
 RS*=3n;if(s<2)continue;
 let D0=RS.toString(2).length-s;
 for(let D=D0;D<D0+2&&D<=s;D++){
  if(D<=1)continue;pairs++;
  const H=P(D)-1n,K=gcd(H,powmod(3n,BigInt(s)*BigInt(D),H)-1n);
  if(K**4n>P(s+D))orderSurvivors.push({s,D,K:K.toString()});
 }
}
assert(pairs===17023&&orderSurvivors.length===22,"order census");
let zChecks=0,stages=[0,0,0,0,0],wordChecks=0,survivors=[],aggregateSurvivors=[];
for(let {s,D} of orderSurvivors){
 const H=P(D)-1n,RS=R(s),H2=H*H;
 for(let Z=0;Z<=4*D-6;Z++){
  zChecks++;const PP=P(s+Z+2),Q=(PP<<BigInt(D))-RS,V=abs(PP-RS),C=gcd(Q,H2);
  if(C*C<=P(s+D))continue;stages[0]++;
  if(C<=R(Math.ceil(s/2)))continue;stages[1]++;
  if(C<=P(Math.ceil(Z/2)+2))continue;stages[2]++;
  const T=gcd(C/gcd(C,H),V/gcd(V,BigInt(D))),qMax=gcd(C,H*T),rMax=gcd(V,BigInt(D)*T);
  if(qMax*qMax<=P(s+D))continue;stages[3]++;
  if(qMax<=R(Math.ceil(s/2))||qMax<=P(Math.ceil(Z/2)+2))continue;stages[4]++;
  aggregateSurvivors.push({s,D,Z,qMax:qMax.toString(),rMax:rMax.toString()});
  for(let u=1;u<s;u++){
   let v=s-u;
   if(qMax<=R(Math.max(u,v)))continue;
   for(let m=0;m<=Z;m++){
    let n=Z-m;if(qMax<=P(Math.max(m,n)+2))continue;
    wordChecks++;
    let C1=P(m+1)-1n,C2=P(n+1)-1n,P1=P(u+m+1),U=R(v)*(R(u)*C1+P1*C2),r=V/gcd(V,U);
    if(rMax%r===0n)survivors.push({s,D,Z,u,v,m,n,r:r.toString()});
   }
  }
 }
}
assert(etaChecks===39126&&zChecks===1770&&stages.join(",")==="2,1,1,1,1"&&wordChecks===18&&survivors.length===0,"final census");
console.log(JSON.stringify({cutoffs:[19564,8514],etaChecks,pairs,orderSurvivors,zChecks,stages,aggregateSurvivors,wordChecks,survivors},null,2));
