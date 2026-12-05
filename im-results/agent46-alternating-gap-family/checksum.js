"use strict";
// Period-three raw tape checksum over F4=F2[w]/(w^2+w+1).
// 0,1,2,3 stand for 0,1,w,w^2. Addition is XOR.
function mul(a,b){let r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&4)a^=7}return r}
function power(n){return [1,2,3][((n%3)+3)%3]}
const potential=[2,2,1,0,0,2];
const common=[[0,0,1,1,1],[0,1,0,-1,2],[1,0,0,1,2],[1,1,0,1,1],[2,0,1,-1,3],[2,1,0,1,4],[3,0,0,-1,4],[3,1,0,-1,5],[4,0,1,-1,0],[4,1,0,-1,1]];
const f0={"0RA":[0,1,0],"1RA":[1,1,0],"0RE":[0,1,4],"1LB":[1,-1,1],"0RB":[0,1,1],"1LA":[1,-1,0],"0LC":[0,-1,2],"1LC":[1,-1,2],"0LE":[0,-1,4]};
const defect=([q,a,b,d,t])=>a^b^potential[q]^mul(power(d),potential[t]);
function applyGap(g,x){return mul(power(-g-1),1^x)}
function hash(G,x=0){for(let i=G.length-1;i>=0;i--)x=applyGap(G[i],x);return x}
function hashRuns(G,x=0){
 for(let i=G.length-1;i>=0;i--){const [g,k]=G[i],period=power(-g-1)===1?2n:3n;for(let j=0;j<Number(k%period);j++)x=applyGap(g,x)}
 return x;
}
// Forward 12-state exact DFA for nonzero canonical checksum.
// Alphabet K must be the actual gap alphabet 0,...,K-1, not a clamping
// abstraction identifying arbitrary gaps >=K-1.
function automaton(K=5){return {tr:Array.from({length:12},(_,i)=>Array.from({length:K},(_,g)=>{const j=((Math.floor(i/4)-g-1)%3+3)%3;return 4*j+(i%4^[1,2,3][j])})),acc:Array.from({length:12},(_,i)=>i%4!==0)}}
function check(){
 if(common.some(x=>defect(x)))throw Error("common defect");
 const defects=Object.fromEntries(Object.entries(f0).map(([f,t])=>[f,defect([5,0,...t])]));
 const expected={"0RA":1,"1RA":0,"0RE":2,"1LB":2,"0RB":1,"1LA":2,"0LC":1,"1LC":0,"0LE":2};
 if(JSON.stringify(defects)!==JSON.stringify(expected))throw Error("F0 defect");
 const run=n=>Array(n).fill(3),B=[2,0,...run(19),2,0,...run(4),4,3],prefix=[0,1,2,3].map(x=>hash(B,x));
 const base=[0,1,2].map(s=>[0,1,2].map(t=>hash([2,0,...run(19),2,0,...run(4),4,...run(9+s),4,...run(1+t),2])));
 const lifts=[0,1,2].map(m=>[0,1,2,3].map(x=>hash([2,0,...run(m)],x)));
 if(JSON.stringify(prefix)!=="[2,1,3,0]"||JSON.stringify(base)!=="[[3,2,1],[3,0,2],[3,1,0]]"||JSON.stringify(lifts)!=="[[2,1,3,0],[0,2,3,1],[1,0,3,2]]"||hash([2,0,2])!==1)throw Error("checksum tables");
 // Verify the exact gap recurrence / DFA on an exhaustive small domain.
 const A=automaton(6);let count=0;
 function visit(G,s){const a=hash(G);if(A.acc[s]!==(a!==0)||s%4!==a)throw Error("DFA");count++;if(G.length<6)for(let g=0;g<6;g++)visit([...G,g],A.tr[s][g])}
 visit([],0);
 return {defects,root:1,prefix,base,lifts,dfaChecks:count};
}
if(require.main===module)console.log(JSON.stringify(check(),null,2));
module.exports={mul,power,potential,defect,hash,hashRuns,automaton,check};
