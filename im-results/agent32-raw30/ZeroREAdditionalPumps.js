// Independent physical-tape checker for the six exact arbitrary-tail pumps.
'use strict';
const fs = require('fs');
const path = require('path');
const rows = [
  {
    "branch": "1LF",
    "i": 15,
    "table": "1RB1LE1RC1RE0RD0RE1LB---1LF0RB0LA0LD",
    "n": 2095,
    "k": 932,
    "s": 1,
    "side": "L",
    "P": "100101010101010010101010101010101001010101010101010",
    "W": "101001001010101010101010",
    "T": "01001010100100101",
    "other": "11111"
  },
  {
    "branch": "1LF",
    "i": 127,
    "table": "1RB---1RC0LF0RD0RE1LB1RA1LF1RE0LC0LB",
    "n": 521,
    "k": 1295,
    "s": 1,
    "side": "R",
    "P": "00010001000001010",
    "W": "00100010001000100010001",
    "T": "1",
    "other": "10111"
  },
  {
    "branch": "1LD",
    "i": 251,
    "table": "1RB0RF1RC1RE0RD0RE1LB1RA1LD0LE0RB---",
    "n": 907,
    "k": 522,
    "s": 2,
    "side": "L",
    "P": "01001100100110011101",
    "W": "11010011001100100110011001",
    "T": "0011001001100100110010011001001",
    "other": "10001"
  },
  {
    "branch": "1LF",
    "i": 20,
    "table": "1RB0LF1RC---0RD0RE1LB0LA1LF1RB0LA0LC",
    "n": 645,
    "k": 1001,
    "s": 0,
    "side": "R",
    "P": "010010000100100001001001001010101",
    "W": "0100101001001010010010100101101",
    "T": "",
    "other": "10111"
  },
  {
    "branch": "1LD",
    "i": 240,
    "table": "1RB---1RC0LE0RD0RE1LB0RF1LD0LE0LF0RA",
    "n": 2008,
    "k": 2367,
    "s": 5,
    "side": "L",
    "P": "000110011001001000110001100110010001100",
    "W": "10010010011001100110010001100",
    "T": "",
    "other": "01100"
  },
{
  "branch": "1LD",
  "i": 271,
  "table": "1RB---1RC0LF0RD0RE1LB1LA1LD0RC0LE0LD",
  "n": 2027,
  "k": 1593,
  "s": 1,
  "side": "R",
  "P": "1000010011001001001001100000001001",
  "W": "10010000001001000010011010110100100100110100110001001",
  "T": "0010011001000010010000100110010000001001000010011",
  "other": "01001"
}
];
function trace(row,z,k,chunk=80){
  const table=row.table.match(/.../g);
  let [s,l,r]=z,h=0,lo=1-l.length,hi=r.length,tape=new Map();
  for(let i=0;i<l.length;i++)tape.set(-i,l[i]);
  for(let i=0;i<r.length;i++)tape.set(i+1,r[i]);
  let states=[z], min=0,max=0;
  function conf(){let L="",R="";for(let i=h;i>=lo;i--)L+=tape.get(i)||"0";for(let i=h+1;i<=hi;i++)R+=tape.get(i)||"0";return [s,L,R]}
  for(let j=1;j<=k;j++){
    const b=tape.get(h)||"0";if(b==="X")throw Error("opaque read "+row.i+" "+j);
    const a=table[2*s+Number(b)];if(!a||a==="---")throw Error("unassigned query "+row.i+" "+j);
    tape.set(h,a[0]);s=a.charCodeAt(2)-65;
    if(a[1]==="R"){lo=Math.min(lo,h);h++;if(h>hi){hi=h;tape.set(h,"0")}}
    else{hi=Math.max(hi,h);h--;}
    min=Math.min(min,h);max=Math.max(max,h);
    if(j%chunk===0||j===k)states.push(conf())
  }
  return {states, min,max};
}
function assert(a,b,label){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(label+" got "+JSON.stringify(a)+" expected "+JSON.stringify(b))}
function expected(r,j,tail=r.T){let w=r.P+r.W.repeat(j)+tail;return [r.s,r.side==="L"?w:r.other,r.side==="R"?w:r.other]}
for(const r of rows){
 const data=JSON.parse(fs.readFileSync(path.join(__dirname,'discovery-46865799811',r.branch+'.json'),'utf8'));
 const literal=data.rows[r.i];
 assert(literal.table,r.table,'literal');
 assert(literal.query,null,'not a late row');
 if(literal.certificate)throw Error('already certified by block candidate');
 const seed=trace(r,[0,'',''],r.n);
 assert(seed.states.at(-1),expected(r,0),'blank seed');
 const cycle=trace(r,expected(r,0,'X'),r.k);
 assert(cycle.states.at(-1),expected(r,1,'X'),'arbitrary tail kernel');
 for(let j=0;j<5;j++)assert(trace(r,expected(r,j),r.k).states.at(-1),expected(r,j+1),'cycle');
 console.log(r.branch+'/'+r.i,'seed',r.n,'period',r.k,'growth',r.W.length,'excursion',cycle.min,cycle.max);
}
