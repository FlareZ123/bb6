// Node: independent zipper regression for row39.
const T="1RB0LE1RC1LE0RD1RE1LB---0LA0RF1RD1RC";
function run(q,l,r,n){for(let i=0;i<n;i++){let x=l[0]||"0";if(x!=="0"&&x!=="1")throw Error("opaque read "+i);let s=T.slice(3*(2*("ABCDEF".indexOf(q))+Number(x)),3*(2*("ABCDEF".indexOf(q))+Number(x))+3);if(s==="---")throw Error("hole "+i);l=s[0]+l.slice(1);if(s[1]==="R"){l=(r[0]||"0")+l;r=r.slice(1)}else{r=l[0]+r;l=l.slice(1)}q=s[2]}return [q,l,r]}
function eq(a,b){if(JSON.stringify(a)!==JSON.stringify(b))throw Error(JSON.stringify({a,b}))}
function canon([q,l,r]){return [q,l.replace(/0+$/,""),r.replace(/0+$/,"")]}
function S(n,w){return ["F","00"+w,"0"+"1".repeat(2*n)]}
function macro(n,w,m,v,t){eq(canon(run(...S(n,w),t)),canon(S(m,v)))}
const kernels=[
[["F","0011X","0Y",6],["F","00X","011Y"]],
[["F","001011X","0Y",8],["F","00X","00011Y"]],
[["F","000X","00011Y",8],["F","00111X","011Y"]],
[["F","000X","0Y",6],["C","111X","1Y"]],
[["C","1L","111R",3],["C","1101L","R"]],
[["C","1L","10000Y",2],["F","001L","000Y"]],
[["C","1L","1110000Y",7],["F","0001L","0000Y"]],
[["C","1L","111110000Y",13],["F","00101101L","00Y"]],
[["F","00100X","0Y",11],["C","1111X","11Y"]]];
for(const [a,b] of kernels)eq(run(...a),b);
eq(run("A","","",9),["F","0011","0"]);
for(let j=0;j<40;j++){let x=(j*1723).toString(2);let p="110".repeat(2*j);macro(j,"11"+x,j+1,x,6);macro(j,"10110"+x,j+1,"111"+x,16);macro(3*j,"0"+x,0,p+"111"+x,8+6*j);macro(3*j+1,"0"+x,0,"0"+p+"111"+x,13+6*j);macro(3*j+2,"0"+x,0,"10110"+p+"111"+x,19+6*j);macro(3*j+1,"1",0,"110"+p+"1111",16+6*j)}
console.log("9 opaque kernels, seed, 240 macro checks passed");