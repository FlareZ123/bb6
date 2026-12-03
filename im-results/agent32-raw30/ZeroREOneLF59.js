'use strict';
const fs=require('fs'),path=require('path');
const table="1RB1LE1RC0RB0RD0RE1LB---1LF1RE1LA0LF";
if(JSON.parse(fs.readFileSync(path.join(__dirname,'discovery-46865799811','1LF.json'),'utf8')).rows[59].table!==table)throw Error('wrong literal');
function run(z,k){let tab=table.match(/.../g),[s,l,r]=z,L=[...l].reverse(),R=[...r].reverse();for(let n=0;n<k;n++){let x=L.at(-1)||"0";if(x==="X"||x==="Y")throw Error("read tail at "+n);let a=tab[2*s+Number(x)];if(a==="---")throw Error("hole");if(a[1]==="R"){L.pop();L.push(a[0]);L.push(R.pop()||"0")}else{L.pop();R.push(a[0])}s=a.charCodeAt(2)-65}return [s,L.slice().reverse().join(""),R.slice().reverse().join("")]}
let test=[
[[0,"",""],20,[0,"","1000001"]],
[[0,"0X","1Y"],1,[1,"11X","Y"]],
[[0,"","1Y"],1,[1,"11","Y"]],
[[1,"1X","1Y"],1,[1,"10X","Y"]],
[[1,"1X","0000Y"],6,[4,"00110X","Y"]],
[[1,"1X","0001Y"],6,[4,"10110X","Y"]],
[[1,"1X","000"],6,[4,"00110X",""]],
[[0,"100X","Y"],3,[0,"X","111Y"]],
[[0,"1","Y"],3,[0,"","111Y"]],
[[4,"0X","Y"],1,[5,"X","1Y"]],
[[4,"1X","0Y"],1,[4,"01X","Y"]],
[[4,"1X","1Y"],1,[4,"11X","Y"]],
[[5,"1X","Y"],1,[5,"X","0Y"]],
[[5,"1110X","Y"],4,[0,"X","1000Y"]],
[[0,"110X","1Y"],4,[4,"Y1110X",""]]
];for(let [z,k,w] of test){let got=run(z,k);if(JSON.stringify(got)!==JSON.stringify(w))throw Error(JSON.stringify({z,k,got,w}))}console.log(test.length+' literal cases passed');
