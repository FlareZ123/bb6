// Exact primitive regression for frozen Raw30 / 1RE / 1LA row 25.
// Usage: node OneREOneLAR25.js
"use strict";
const table="1RB0LC1RC0LB0RD1RE1LB---1LA1RF1RD0RC".match(/.../g);
function step(s) {
  const a=table[2*s.q+Number(s.R[0]||"0")];
  if(a==="---") throw Error("unassigned D1");
  const w=a[0],q=a.charCodeAt(2)-65;
  return a[1]==="R" ? {q,L:w+s.L,R:s.R.slice(1)}
    : {q,L:s.L.slice(1),R:(s.L[0]||"0")+w+s.R.slice(1)};
}
const norm=s=>s.replace(/0+$/,"");
const eq=(a,b)=>a.q===b.q&&norm(a.L)===norm(b.L)&&norm(a.R)===norm(b.R);
function run(s,n){for(let i=0;i<n;i++)s=step(s);return s}
const A="111",M="110",Z="000",J="001";
function left(p,v){return A.repeat(p)+M+v.map((q,i)=>A.repeat(q)+(i===v.length-1?"":M)).join("")}
function H(v){if(v.length<2)throw Error("terminal");return Array(v[0]).fill(0).concat(v[1]+1,v.slice(2))}
function rank(v){let r=0n,e=-1n;for(let i=0;i<v.length-1;i++){e+=BigInt(v[i])+1n;r+=1n<<e}return r}
function weight(v){return v.reduce((a,b)=>a+b,0)+v.length-1}
let cases=0,rcases=0;
function check(s,k,t){const u=run(s,k);if(!eq(u,t))throw Error(JSON.stringify({s,k,t,u}));cases++}
function checkH(v){const next=H(v);if(rank(v)!==rank(next)+1n||weight(v)!==weight(next)||rank(next)>=(1n<<BigInt(weight(next)-1)))throw Error("rank");rcases++}
check({q:0,L:"",R:""},25,{q:5,L:left(0,[1]),R:""});
for(let p=0;p<8;p++)for(let q=0;q<8;q++)for(let c=0;c<6;c++)for(let k=0;k<4;k++){
  for(const v of [[q,c+1],[q,c,k+1],[q,c,k,2]]){
    const tail=H(v),R=Z.repeat(k)+J;
    check({q:5,L:left(p,v),R:""},18*p+12*q+41,{q:5,L:left(p+1,tail),R:""});
    if(k>0)check({q:5,L:left(p,v),R},18*p+12*q+41,{q:5,L:left(p+1,tail),R:R.slice(3)});
    else check({q:5,L:left(p,v),R},18*p+12*q+35,{q:5,L:left(0,[p,...tail]),R:""});
    checkH(v);
  }
}
for(let p=0;p<12;p++)for(let r=1;r<9;r++){
  const s={q:5,L:left(p,[r]),R:""};
  if(p===0)check(s,12*r+26,{q:5,L:left(0,[...Array(r).fill(0),1]),R:""});
  else check(s,3*p+12*r+32,{q:5,L:left(1,[...Array(r-1).fill(0),1]),R:Z.repeat(p-1)+J});
}
for(let r=1;r<13;r++){
  let v=[...Array(r-1).fill(0),1];
  if(rank(v)!==(1n<<BigInt(r-1))-1n)throw Error("seed rank");
  while(v.length>1){checkH(v);v=H(v)}
}
console.log(JSON.stringify({primitive_macro_cases:cases,rank_cases:rcases}));
