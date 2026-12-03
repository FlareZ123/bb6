// Exact grouped two-positive valuation trapping census.
// Usage: node grouped_seam_trap.mjs [maxValuation=4096]
// p=24 operations are exact IEEE integers/dyadics below 2^53;
// every unresolved pair is refined with full BigInt p=96.
const N=Number(process.argv[2]||4096),M=2**24,MB=BigInt(M);
const ceil=(n,d)=>(n+d-1n)/d;
function group(a,m,R,prec,number){
 const M0=1n<<BigInt(prec),d=R.toString(2).length-1-a;
 const den=1n<<BigInt(a+m+1+d),C=(1n<<BigInt(m+1))-1n;
 const co=[M0*R/den,ceil(M0*R,den),M0*R*C/den,ceil(M0*R*C,den),
 M0*R/(2n*den),ceil(M0*R,2n*den),M0*R*C/(2n*den),ceil(M0*R*C,2n*den)];
 const data={a,m,d,co,slo:M0*(den-R*C)/R,shi:ceil(M0*(den-R*C),R),
 bot:ceil(M0*R*(C+1n),2n*den),top:M0*R*(2n*C+1n)/(2n*den)};
 if(number){data.co=co.map(Number);for(const k of ["slo","shi","bot","top"])data[k]=Number(data[k]);}
 return data;
}
let groups=[],R=1n;
for(let a=1;a<=N;a++){
 R*=3n;const d=R.toString(2).length-1-a,delta=R-(1n<<BigInt(a+d));
 // Exact seam criterion; once it fails, all larger m are uniform.
 for(let m=0;(delta<<BigInt(m+2))<R;m++)groups.push(group(a,m,R,24,true));
}
function image(U,g){
 let out=[],det=true,c=g.co;
 for(const [l,h] of U){let count=0;
  for(let i=0;i<8;i+=4){
   let lo=Math.max(M/2,Math.floor(c[i]*l/M)+c[i+2]-1);
   let hi=Math.min(M,Math.ceil(c[i+1]*h/M)+c[i+3]+1);
   if(lo<=hi){out.push([lo,hi]);count++;}
  }
  if(count>1)det=false;
 }
 out.sort((a,b)=>a[0]-b[0]);let v=[];
 for(let p of out){let t=v.at(-1);if(t&&p[0]<=t[1])t[1]=Math.max(t[1],p[1]);else v.push(p);}
 return [v,det];
}
function trap(a,b){
 let U=[[M/2,M]];
 for(let i=0;i<32;i++){
  const [V,d1]=image(U,a),[W,d2]=image(V,b);
  if(d1&&d2)return [i,U.length+V.length];
  U=W;
 }
 return null;
}
const M96=1n<<96n,max=(a,b)=>a>b?a:b,min=(a,b)=>a<b?a:b;
function image96(U,g){
 let out=[],det=true,c=g.co;
 for(const [l,h] of U){let count=0;
  for(let i=0;i<8;i+=4){
   const lo=max(M96/2n,c[i]*l/M96+c[i+2]-1n);
   const hi=min(M96,ceil(c[i+1]*h,M96)+c[i+3]+1n);
   if(lo<=hi){out.push([lo,hi]);count++;}
  }
  if(count>1)det=false;
 }
 out.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);let v=[];
 for(const p of out){const t=v.at(-1);if(t&&p[0]<=t[1])t[1]=max(t[1],p[1]);else v.push(p);}
 return [v,det];
}
function trap96(a,b){
 let U=[[M96/2n,M96]];
 for(let i=0;i<64;i++){
  const [V,d1]=image96(U,a),[W,d2]=image96(V,b);
  if(d1&&d2)return [i,U.length+V.length];
  U=W;
 }
 return null;
}
let pairs=0,separated=0,need=0,passed=0,maxi=0,maxc=0,fail=[],hist={};
for(let i=0;i<groups.length;i++)for(let j=i+1;j<groups.length;j++){
 const a=groups[i],b=groups[j];
 if(!a.m&&!b.m)continue; // previously completed no-zero census
 pairs++;
 if((b.slo>=a.bot&&b.shi<=a.top)||(a.slo>=b.bot&&a.shi<=b.top)){separated++;continue;}
 need++;
 const z=trap(a,b);
 if(z){passed++;maxi=Math.max(maxi,z[0]);maxc=Math.max(maxc,z[1]);hist[z[0]]=(hist[z[0]]||0)+1;}
 else fail.push([a.a,a.m,b.a,b.m]);
}
let pass96=0,maxi96=0,maxc96=0,hist96={},unresolved=[];
for(const [a,m,b,n] of fail){
 const z=trap96(group(a,m,3n**BigInt(a),96,false),group(b,n,3n**BigInt(b),96,false));
 if(z){pass96++;maxi96=Math.max(maxi96,z[0]);maxc96=Math.max(maxc96,z[1]);hist96[z[0]]=(hist96[z[0]]||0)+1;}
 else unresolved.push([a,m,b,n]);
}
const report={N,groups:groups.length,maxm:Math.max(...groups.map(x=>x.m)),pairs,separated,need,passed24:passed,maxi24:maxi,maxc24:maxc,hist24:hist,refined:fail.length,pass96,maxi96,maxc96,hist96,unresolved};
console.log(JSON.stringify(report,null,2));
if(unresolved.length)process.exitCode=1;
