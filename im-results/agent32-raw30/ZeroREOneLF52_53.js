// Literal finite kernels for 1LF rows 52 and 53. X,Y are opaque tails.
'use strict';
const fs=require('fs'),path=require('path');
const table=["1RB0LE1RC0LB0RD0RE1LB---1LF0RE1LA---","1RB0LE1RC0LD0RD0RE1LB0LB1LF0RE1LA---"];
function run(t,z,k){let tab=t.match(/.../g),[s,l,r]=z,L=[...l].reverse(),R=[...r].reverse();for(let n=0;n<k;n++){let x=L.at(-1)||"0";if(x==="X"||x==="Y")throw Error("read tail");let a=tab[2*s+Number(x)];if(a==="---")throw Error("hole");if(a[1]==="R"){L.pop();L.push(a[0]);L.push(R.pop()||"0")}else{L.pop();R.push(a[0])}s=a.charCodeAt(2)-65}return [s,L.slice().reverse().join(""),R.slice().reverse().join("")]}
let assertions=0;function ck(t,z,k,w){let x=run(t,z,k);if(JSON.stringify(x)!==JSON.stringify(w))throw Error(JSON.stringify({z,k,w,x}));assertions++}
let rows=JSON.parse(fs.readFileSync(path.join(__dirname,'discovery-46865799811','1LF.json'),'utf8')).rows;
if(rows[52].table!==table[0]||rows[53].table!==table[1])throw Error('wrong literal');
for(let t of table){ck(t,[0,"",""],15,[0,"","1101111"]);ck(t,[0,"0X","11Y"],3,[1,"X","001Y"]);ck(t,[0,"","11Y"],3,[1,"","001Y"]);ck(t,[1,"11X","00Y"],2,[1,"X","0000Y"]);for(let b of ["0","1"]){ck(t,[1,"0X","00"+b+"Y"],5,[4,b+"011X","Y"]);ck(t,[1,"","00"+b+"Y"],5,[4,b+"011","Y"]);ck(t,[4,"10X",b+"Y"],1,[4,b+"00X","Y"])}ck(t,[1,"0X","00"],5,[4,"0011X",""]);ck(t,[1,"","00"],5,[4,"0011",""]);ck(t,[4,"10X",""],1,[4,"000X",""]);ck(t,[4,"00X","Y"],2,[0,"X","11Y"]);ck(t,[0,"11X","Y"],4,[0,"X","11Y"])}
console.log(assertions+' literal cases passed');
