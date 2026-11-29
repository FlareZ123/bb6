// Exact arbitrary-tail insertion certificates.
function check(){const rows=[[78,"1RB---_1RC0LB_0RD0RE_1LD1LB_0RF0LA_1RA---",533,150,16,"0"+"111"+"0".repeat(10)+"111"],[80,"1RB---_1RC0LB_0RD0RE_1LD1LB_0RF0LB_1RA---",605,162,14,"0"+"111"+"0".repeat(4)+"111"+"00"+"111"]];
function run(lit,t,q,l,r){const a=lit.split("_").flatMap(x=>[x.slice(0,3),x.slice(3)]);for(let i=0;i<t;i++){let b=l[0]||"0";if(b!=="0"&&b!=="1")throw Error("opaque L");const op=a[2*q+ +b];if(op==="---")throw Error("hole");q=op.charCodeAt(2)-65;if(op[1]==="L"){l=l.slice(1);r=op[0]+r}else{if(r[0]==="R")throw Error("opaque R");l=(r[0]||"0")+op[0]+l.slice(1);r=r.slice(1)}}return [q,l,r]}
function eq(x,y){if(JSON.stringify(x)!==JSON.stringify(y))throw Error(JSON.stringify({x,y}))}
for(const [id,lit,entry,period,z,tail] of rows){const prefix="1"+"0".repeat(z),block="0111";eq(run(lit,entry,0,"",""),[4,"101",prefix+tail]);eq(run(lit,period,4,"101",prefix+"R"),[4,"101",prefix+block+"R"]);for(let k=0;k<10;k++)eq(run(lit,period,4,"101",prefix+block.repeat(k)+tail),[4,"101",prefix+block.repeat(k+1)+tail]);}
return {rows:rows.map(([id,lit,entry,period,z,tail])=>({id,lit,entry,period,prefix:"1"+"0".repeat(z),tail})),opaqueTailRules:2,instances:20};}
console.log(JSON.stringify(check(),null,2));
