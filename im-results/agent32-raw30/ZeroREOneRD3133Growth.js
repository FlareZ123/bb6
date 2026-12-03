// Exact sparse-zipper kernels for the joint 31/33 proof; no finite-depth inference.
const assert=require("node:assert/strict");
const literals=["1RB1LB1RC0LD0RD0RE1LB0LA1RD0RF0LB---","1RB1LB1RC0LD0RD0RE1LB0LA1RD1RF0RD---"];
const tables=literals.map(x=>x.match(/.../g));
const words=[[2,2,2,2,6,7,2,2,2,2,2],[9,2,2,6,7,2,2,2,2,2],[2,2,3,7,4,2,9,2,2,2],[9,3,7,4,2,9,2,2,2],[8,12,4,16,2,2,2],[2,17,4,16,2,2,2],[24,4,16,2,2,2],[2,2,2,2,6,7,2,2,2,2,2,9,2]];
const delta=[0,1,0,0,1,0,1],cc=[[24,157,24,178,33,24,235],[22,141,22,164,29,22,207]],P="01111",Q="00101";
const pack=xs=>xs.map(n=>"0"+"1".repeat(n)).join("");
const W=pack([9,2]),T0=pack([14,14,2,4,2,6]);
function step(c,t){let [q,l,r]=c,a=l[0]||"0",ins=t[2*q+(+a)];if(l[0]==="X"||ins==="---"||!ins)throw Error("opaque read "+JSON.stringify(c));if(ins[1]==="R"&&r[0]==="Y")throw Error("opaque head "+JSON.stringify(c));return ins[1]==="R"?[ins.charCodeAt(2)-65,(r[0]||"0")+ins[0]+l.slice(1),r.slice(1)]:[ins.charCodeAt(2)-65,l.slice(1),ins[0]+r]}
function run(c,n,t){for(let i=0;i<n;i++)c=step(c,t);return c}
function eq(a,b){assert.deepEqual(a,b)}
function C(n,i,T){return [0,"01"+P.repeat(n)+pack(words[i])+T,"0"]}
const entry=[7140,6390];
let testCount=0;
for(let v=0;v<2;v++){let t=tables[v];eq(run([0,"01X","0"],12,t),[0,"11X",Q]);eq(run([0,"11"+P+"X",Q+"Y"],5,t),[0,"11X",Q+Q+"Y"]);eq(run([0,"01X","0"+Q+"Y"],11-2*v,t),[0,"01"+P+"X","0Y"]);testCount+=3;for(let i=0;i<7;i++){eq(run([0,"11"+pack(words[i])+"X",Q+"Y"],cc[v][i],t),[0,"01"+pack(words[i+1])+"X","0"+Q.repeat(delta[i])+"Y"]);testCount++;for(let n=0;n<6;n++){for(const T of ["","0","010100111","111001001"]){eq(run(C(n,i,T),12+5*n+cc[v][i]+(11-2*v)*(n+delta[i]),t),C(n+delta[i],i+1,T));testCount++}}}eq(run([0,"",""],entry[v],t),C(14,0,T0));testCount++;let c=C(14,0,T0);for(let k=0;k<8;k++){let n=14+3*k;c=run(c,(v?98:112)*n+(v?816:904),t);eq(c,C(n+3,0,W.repeat(k+1)+T0));testCount++}}
console.log("Passed "+testCount+" exact kernel, phase, entry and epoch checks; symbolic kernels support the all-n proof.");
