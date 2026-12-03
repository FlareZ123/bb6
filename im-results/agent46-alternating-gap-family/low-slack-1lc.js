"use strict";
const {join,classify}=require("./nested-odd.js");
const {leading3,cleanRuns,shiftLead}=require("./borrowed-counters.js");
const {partialClean}=require("./post-clean.js");
const {terminalTail}=require("./minimum-slack-halts.js");
const {section1LC}=require("./section-1LC.js");
const p5=k=>5n**BigInt(k),word=s=>[...s].map(x=>[Number(x),1n]);
function lowSlack1LC(xs){
 const k=xs.length-1;
 if(k<4||xs.some(x=>typeof x!=="bigint"||x<0n)||xs[k]<1n)return null;
 const p=p5(k-1),m=xs[0],q=m/9n;
 if(m%9n!==5n||q>p-4n)return null;
 const slack=i=>xs[i]-(i===k?1n:9n*p5(k-i-1));
 for(let i=1;i<=k;i++)if(slack(i)<0n)return null;
 const s=slack(1),v=slack(2),w=slack(3),u=slack(4);
 if(s>3n)return null;
 const r=p-1n-q,j=5n*q+2n,n=6n*j,a=partialClean(xs,1,j);
 let N=5n*j,C=a.cost+j*(10n*m+254n)+135n*j*(j-1n),gates={3:1n};
 const add=(n,c)=>{N+=n;C+=c};
 const H=n+7n;
 add(5n,303n+50n*n);
 add(1n,35n+10n*H);
 add(8n,660n+80n*H);
 const j2=r-(s===0n?2n:s<3n?1n:0n);
 const b=partialClean(xs,2,q),e=partialClean(xs,2,q+j2),last=partialClean(xs,2,p-1n);
 const ell=leading3(b.G),D=3n*r+1n-(leading3(last.G)-ell);
 const h=H+7n,M=D+s-4n;
 add(5n*j2-3n,e.cost-b.cost-10n*ell*j2+j2*(50n*h+10n*M+254n)+135n*j2*(j2-1n)-30n*h-135n);
 const L=h+6n*j2,T=i=>terminalTail(xs,i),even=(i)=>{const a=section1LC(T(i));if(classify(a.G)!=="even"||a.gate!==null)throw Error("terminal tail");return {Q:a.G.slice(2),cost:a.cost}};
 const lead=(l,R)=>join(word("20"),[[3,l]],R);
 const finish=G=>({kind:"even",G,N,C,gates});
 const dec=U=>{if(U[0]?.[0]!==2)throw Error("terminal tail marker");return join([[2,U[0][1]-1n]],U.slice(1))};
 const b8=(l,x,Tail)=>lead(l,join(word("20"),x?join(word("2"),[[3,x-1n]],Tail):join(word("1"),dec(Tail))));
 if(s===1n){add(4n,(v?220n:224n)+40n*L);return finish(v?lead(L+5n,join(word("20"),[[3,v-1n]],T(3))):lead(L+6n,join(word("0"),[[3,w]],T(4))))}
 if(s===2n){let z=even(3);add(7n,468n+70n*L+10n*v+z.cost);return finish(lead(L+8n+v,z.Q))}
 if(s===3n){add(4n,220n+40n*L);return finish(b8(L+4n,v,T(3)))}
 // s=0: a second direct gate on the exact terminal tail T3.
 add(5n,303n+50n*L);
 const K=L+7n;
 if(v===0n){gates[2]=1n;C+=4n*K+6n;return {kind:"halt",G:join([[3,K]],word("1"),T(3)),N,C,gates}}
 gates[3]=2n;
 if(v===1n){
  if(w===0n){let z=even(5);add(9n,658n+90n*K+10n*u+z.cost);return finish(lead(K+10n+u,z.Q))}
  if(w===1n){add(11n,989n+110n*K);return finish(b8(K+12n,u,T(5)))}
  let z=even(4);add(11n,449n+110n*K+320n+10n*(w-1n)+171n+z.cost);return finish(lead(K+11n,join(word("4"),shiftLead(z.Q,w-2n))))
 }
 if(v===2n){let z=even(4);add(8n,539n+80n*K+10n*w+z.cost);return finish(lead(K+9n+w,z.Q))}
 if(v===3n){add(10n,850n+100n*K);return finish(b8(K+11n,w,T(4)))}
 let z=even(3);add(10n,771n+100n*K+10n*v+z.cost);return finish(lead(K+10n,join(word("4"),shiftLead(z.Q,v-4n))))
}
module.exports={lowSlack1LC};
