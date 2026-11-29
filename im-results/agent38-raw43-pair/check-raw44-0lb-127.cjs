const lit="1RB---_1RC0LB_0RD0RE_1LD1LB_1RA0RF_0RD0LE",P="11110",U="1111110",W="1110110",K="111011",H="10100";
const a=lit.split("_").flatMap(x=>[x.slice(0,3),x.slice(3)]);
function run(t,q,l,r){for(let i=0;i<t;i++){let b=l[0]||"0";if(!/[01]/.test(b))throw Error("opaque L");let op=a[2*q+ +b];if(op==="---")throw Error("hole");q=op.charCodeAt(2)-65;if(op[1]==="L"){l=l.slice(1);r=op[0]+r}else{if(r[0]==="R")throw Error("opaque R");l=(r[0]||"0")+op[0]+l.slice(1);r=r.slice(1)}}return [q,l,r]}
function eq(t,q,l,r,Q,L,R){const got=run(t,q,l,r);if(JSON.stringify(got)!==JSON.stringify([Q,L,R]))throw Error(JSON.stringify({t,q,l,r,got,want:[Q,L,R]}))}
const turns=[["11101","111011",2,81],["111011","1111",2,59],["1111","111111111",1,70],["111111111","11101",2,65]];
eq(29,4,"101",P+U+"R",4,H+K,P+"R");eq(29,4,H+"L",P+U+"R",4,H+W+"L",P+"R");eq(15,1,W+"L","111R",1,"L",U+"111R");eq(17,1,K,"111R",4,"101",P+"111R");eq(698,0,"","",4,"101",P+U.repeat(3)+"11101");
for(const [s,t,k,c] of turns){eq(c,4,H+"L",P+s,1,W.repeat(k)+"L",t);for(let n=1;n<=50;n++)eq(44*n+c+15*k+2,4,"101",P+U.repeat(n)+s,4,"101",P+U.repeat(n-1+k)+t)}
console.log("8 exact rules, 1 authentic entry, 200 phase regressions passed");