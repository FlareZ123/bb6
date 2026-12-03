'use strict';
const fs=require('fs'),path=require('path');
const specs=[["1LD",8,"1RB0LA1RC0LA0RD0RE1LB---1LD1RF1RA0RE",2,2,11,27],["1LF",41,"1RB0LA1RC1RA0RD0RE1LB---1LF0RF1LA1LB",4,4,13,31],["1LF",42,"1RB0LA1RC1RA0RD0RE1LB---1LF0RF1LA0LC",6,4,15,33]];
function run(t,z,k){let tab=t.match(/.../g),[s,l,r]=z,L=[...l].reverse(),R=[...r].reverse();for(let n=0;n<k;n++){let x=L.at(-1)||"0";if(x==="X"||x==="Y")throw Error("read tail");let a=tab[2*s+Number(x)];if(a==="---")throw Error("hole");if(a[1]==="R"){L.pop();L.push(a[0]);L.push(R.pop()||"0")}else{L.pop();R.push(a[0])}s=a.charCodeAt(2)-65}return [s,L.slice().reverse().join(""),R.slice().reverse().join("")]}
let count=0;function ck(t,z,k,w){let x=run(t,z,k);if(JSON.stringify(x)!==JSON.stringify(w))throw Error(JSON.stringify({z,k,x,w}));count++}
for(let [branch,i,t,stride,last,special,seed] of specs){
 let rows=JSON.parse(fs.readFileSync(path.join(__dirname,'discovery-46865799811',branch+'.json'),'utf8')).rows;
 if(rows[i].table!==t)throw Error('wrong literal');
 ck(t,[0,'',''],seed,[0,'011011111','']);
 ck(t,[0,'0X','0000Y'],11,[0,'X','00011Y']);
 ck(t,[0,'0X',''],11,[0,'X','00011']);
 ck(t,[4,'1X','11Y'],stride,[4,'101X','Y']);
 ck(t,[4,'1X','00Y'],last,[0,'011X','Y']);
 ck(t,[4,'1X','01Y'],last,[0,'111X','Y']);
 ck(t,[4,'1X','0'],last,[0,'011X','']);
 ck(t,[4,'1X',''],last,[0,'011X','']);
 ck(t,[0,'','00000000Y'],11,[0,'','000110000Y']);
 ck(t,[0,'','000110000Y'],special,[0,'0111','011000Y']);
 ck(t,[0,'0111','011000Y'],last+3,[0,'011011111','0Y']);
 for(let n=0;n<12;n++){
  ck(t,[0,'011X','0'+'11'.repeat(n+1)+'00Y'],3+stride*n+last,[0,'011'+'01'.repeat(n)+'01111X','Y']);
  ck(t,[0,'01X','0001'+'11'.repeat(n)+'00Y'],6+stride*n+last,[0,'011'+'01'.repeat(n)+'01111X','Y']);
 }
}
console.log(count+' exact and parameterized cases passed');
