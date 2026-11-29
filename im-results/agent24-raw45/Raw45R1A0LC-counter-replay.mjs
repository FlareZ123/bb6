#!/usr/bin/env node
// Raw45 binary-counter recurrence: exact literal tables, symbolic packet and finite epoch tests.
const variants=[
  [
    "defect",
    "0LE",
    "1LF0RE",
    "1LC",
    "defect",
    1,
    0,
    1
  ],
  [
    "lb0",
    "1LE",
    "0LF1LC",
    "0LB",
    "pair",
    2,
    8,
    0
  ],
  [
    "ra0",
    "1LE",
    "0LF1LC",
    "0RA",
    "pair",
    0,
    4,
    0
  ],
  [
    "rb0",
    "1LE",
    "0LF1LC",
    "0RB",
    "pair",
    0,
    8,
    0
  ],
  [
    "rc0",
    "1LE",
    "0LF1LC",
    "0RC",
    "pair",
    -1,
    5,
    0
  ],
  [
    "la1z",
    "1LE",
    "0LF1LC",
    "1LA",
    "pair",
    2,
    4,
    1
  ],
  [
    "lb1z",
    "1LE",
    "0LF1LC",
    "1LB",
    "pair",
    2,
    8,
    1
  ],
  [
    "rd1z",
    "1LE",
    "0LF1LC",
    "1RD",
    "pair",
    1,
    5,
    0
  ],
  [
    "rd0",
    "1LE",
    "1LF1LC",
    "0RD",
    "pair",
    0,
    4,
    0
  ],
  [
    "re0",
    "1LE",
    "1LF1LC",
    "0RE",
    "pair",
    0,
    6,
    0
  ],
  [
    "la1",
    "1LE",
    "1LF1LC",
    "1LA",
    "pair",
    2,
    4,
    0
  ],
  [
    "lb1",
    "1LE",
    "1LF1LC",
    "1LB",
    "pair",
    2,
    8,
    0
  ],
  [
    "lc1",
    "1LE",
    "1LF1LC",
    "1LC",
    "pair",
    1,
    5,
    0
  ],
  [
    "rb1",
    "1LE",
    "1LF1LC",
    "1RB",
    "pair",
    1,
    3,
    0
  ],
  [
    "rc1",
    "1LE",
    "1LF1LC",
    "1RC",
    "pair",
    1,
    7,
    0
  ],
  [
    "eSweep",
    "1LE",
    "0LF1LE",
    "0RC",
    "sweep",
    -1,
    5,
    0
  ],
  [
    "fBase1",
    "1RE",
    "0LF---",
    "0RB1LF",
    "base1",
    -1,
    4,
    0
  ],
  [
    "fSweep",
    "1RE",
    "0LF---",
    "0RD1LF",
    "sweep",
    -1,
    5,
    0
  ]
];
function table(v){return ("1RB0LC_1RC1RA_0RD"+v[1]+"_1LD1RB_"+v[2]+"_"+v[3].padEnd(6,"-")).replaceAll("_","").match(/.../g)}

function run(a,z,n){let [q,l,r]=z;for(let i=0;i<n;i++){let b=l[0]||"0";if(b!=="0"&&b!=="1")throw Error("read symbolic cell "+JSON.stringify([q,l,r,i]));let k=a[2*q+Number(b)];if(k==="---")throw Error("hole "+JSON.stringify([i,q,l,r]));if(k[1]==="R"){l=(r[0]||"0")+k[0]+l.slice(1);r=r.slice(1)}else{r=k[0]+r;l=l.slice(1)}q="ABCDEF".indexOf(k[2]);}return [q,l,r]}

function trim(z){return [z[0],z[1].replace(/0+$/,""),z[2].replace(/0+$/,"")]}

function eq(got,want,label){if(JSON.stringify(got)!==JSON.stringify(want))throw Error(label+" got "+JSON.stringify(got)+" expected "+JSON.stringify(want))}

function count(m,a,b){return (a+b+2)*(2**m-1)-a*m}

function epoch(v,N){let [,c1,e,f,kind,d,c,z]=v;let M=N+d;
 if(kind==="base1"){let P=N+3;return [N+2,N+4+count((N-2)/2,2,6)+7+P+4+count(N/2,2,6)]}
 let a=kind==="defect"?4:2,b=kind==="pair"?6:8;
 let m=Math.floor((M-2)/2),C=count(m,a,b);
 let pre=kind==="defect"?2*N+3:N+c;
 if(M%2===0)return [M+4,pre+C-z*b+7];
 let odd=kind==="defect"?2*M+2:kind==="pair"?M+3:M+5;
 return [M+3,pre+2*C-z*b+odd+7]
}

function check(variants){
let tested=0,total=0;const rows=[];
for(const v of variants){const a=table(v),name=v[0],kind=v[4];eq(trim(run(a,[0,"",""],7)),[0,"1111",""],name+" blank");
 if(kind==="pair"||kind==="defect")eq(run(a,[2,"11X","Y"],kind==="pair"?2:4),[2,"X","11Y"],name+" sweep packet");
 if(v[0]==="eSweep")eq(run(a,[4,"1X","Y"],1),[4,"X","1Y"],name+" sweep packet");
 if(v[0]==="fSweep"||v[0]==="fBase1")eq(run(a,[5,"1X","Y"],1),[5,"X","1Y"],name+" sweep packet");
 const base=kind==="base1"?1:2;
 eq(run(a,[0,"0"+"1".repeat(base)+"X","1YZ"],2),[0,"Y"+"1".repeat(base+2)+"X","Z"],name+" put packet");
 for(let k=0;k<=12;k++){let A=kind==="defect"?4:2,B=kind==="pair"||kind==="base1"?6:8;let right="1YZ";let L="1".repeat(base+2*k+1);
 let want=k===0?[0,"0"+"1".repeat(base),right]:[0,"1".repeat(base+1),"1".repeat(2*k-1)+"0"+right];
 eq(trim(run(a,[0,L,right],A*k+B)),want,name+" reset k="+k);
 }
 for(let N=4;N<=22;N+=2){let [M,cost]=epoch(v,N);eq(trim(run(a,[0,"1".repeat(N),""],cost)),[0,"1".repeat(M),""],name+" epoch N="+N);tested++;total+=cost}
 let [M,cost]=epoch(v,4); rows.push([name,M,cost]);
}
return {tested,total,rows};
}
console.log(JSON.stringify(check(variants),null,2));
