// Exact integer aggregate census for TwoPositiveRepeat.md.
function gcd(a,b){while(b){let t=a%b;a=b;b=t;}return a;}
const P=n=>1n<<BigInt(n),R=n=>3n**BigInt(n);
const limits={3:{positive:[26,75],negative:[75,75]},4:{positive:[14,19],negative:[36,6]},5:{positive:[11,11],negative:[16,5]},6:{positive:[9,8],negative:[12,4]},7:{positive:[8,7],negative:[9,4]}};
let stats={}, survivors=[];
for(let b=3;b<=7;b++)for(const sign of ["positive","negative"]){
 const [S,Zmax]=limits[b][sign],st={aggregates:0,gap:0,gcd:0,quadratic:0,cubic:0,quartic:0};stats[b+"-"+sign]=st;
 for(let s=2;s<=S;s++)for(let Z=0;Z<=Zmax;Z++){
 let L0=Z+2,A=b*s,L=b*L0,V0=P(s+L0)-R(s);
 if((V0>0n)!==(sign==="positive"))continue;
 if(b===3&&sign==="positive"&&Z>3*s-3)continue;
 if(b===3&&sign==="negative"&&Z>s)continue;
 let V=V0>0n?V0:-V0,RA=R(A),dmin=RA.toString(2).length-A;
 for(let D=dmin;D<=Math.min(A,dmin+2*b-1);D++){
 st.aggregates++;
 if(A+(b-1)*L0>=3*D)continue;st.gap++;
 let H=P(D)-1n,Q=P(A+L+D)-RA,cap=gcd(Q,H*H);
 if(cap<=1n)continue;st.gcd++;
 let rcap=gcd(V,BigInt(D)*(cap/gcd(cap,H)));
 let qcap=cap<rcap*H?cap:rcap*H;
 if(P(A+L+D)>=P(L0)*qcap*qcap)continue;st.quadratic++;
 if(P(3*A+(2*b-3)*Z)>=P(6*b+9)*RA*rcap**3n)continue;st.cubic++;
 if(b===3&&sign==="negative"&&P(12*s)>=P(68)*R(3*s)*rcap**4n)continue;st.quartic++;
 survivors.push({b,s,Z,D,sign});
 }
 }
}
console.log(JSON.stringify({stats,survivors},null,2));
if(survivors.length)process.exitCode=1;
