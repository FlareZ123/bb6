"use strict";
// The checker uses only the finite certificate, not a simulator or learned DFA.
// Local transition coding: 4*q+2*write+direction (right=1), 24=hole.
const assert=(p,m)=>{if(!p)throw Error(m)};
const table=[7,17,11,21,14,22,24,16,3,7,18,8];
function check(c){
 const H=c.histories;
 assert(H[0].length===0,"empty boundary");
 assert(JSON.stringify(H[c.start])===JSON.stringify([8,5,6,4,7,3,7,4,7,2]),"root history");
 for(let h of H){assert(h.length%2===0,"history parity");for(let j=0;j<h.length;j++)assert(Number.isInteger(h[j])&&(j%2?h[j]>=0&&h[j]<6:h[j]>=6&&h[j]<12),"history code")}
 function local(p,r,a,b){let k=0;for(let j=0;j<p.length;j+=2){let q=p[j]-6;for(;;){let t=table[2*q+a];if(t===24)return false;a=(t>>1)&1;let v=t>>2;if(!(t&1)){if(v!==p[j+1])return false;break}if(r[k++]!==v+6||k>=r.length)return false;q=r[k++]}}return k===r.length&&a===b}
 function path(t){assert(/^[01]*$/.test(t.x)&&/^[01]*$/.test(t.y)&&t.path.length===t.x.length+1&&t.x.length===t.y.length,"path length");for(let i=0;i<t.x.length;i++){let a=H[t.path[i]],b=H[t.path[i+1]];assert(a&&b&&local(a,b,+t.x[i],+t.y[i]),"bad cell "+i)}}
 const norm=w=>w.replace(/0+$/,""),wp=(p,n)=>p[0]+p[1].repeat(n)+p[2]+p[3].repeat(n)+p[4];
 assert(c.words.length===49&&c.words[0]==="10101001"&&c.phase.length===18,"entry and counts");
 assert(c.words[48]===wp(c.phase[0],0),"entry phase");
 for(let i=0;i<48;i++){let t=c.prefix[i];path(t);assert(t.path[0]===c.start&&t.path.at(-1)===0,"prefix endpoints");assert(t.x===c.words[i]+"0".repeat(c.pad)&&norm("101"+t.y)===c.words[i+1],"prefix words")}
 function checkBridge(A,B,g){
 const {p,x,m,y,s,u,up,v,vp,d,e}=g;
 assert(u+x===x+up&&v+y===y+vp,"commutation");
 function parts(f,h){return [p+(f?"":x),f?u:up,(f?x:"")+m+(h?"":y),h?v:vp,(h?y:"")+s]}
 assert(JSON.stringify(parts(d,e))===JSON.stringify(A)&&JSON.stringify(parts(!d,!e))===JSON.stringify(B),"bridge decomposition")
 }
 for(let i=0;i<18;i++){let t=c.transitions[i],p=c.phase[i],q=c.phase[(i+1)%18],inc=+(i===17);assert(t.inc===inc&&t.parts.length===5,"phase");
 t.parts.forEach(path);assert(t.parts[0].path[0]===c.start&&t.parts[4].path.at(-1)===0,"phase endpoints");for(let j=0;j<4;j++)assert(t.parts[j].path.at(-1)===t.parts[j+1].path[0],"adjacent boundaries");for(let j of [1,3])assert(t.parts[j].path[0]===t.parts[j].path.at(-1),"loop");
 let A=t.parts.map(x=>x.x),B=t.parts.map(x=>x.y);B[0]="101"+B[0];assert(JSON.stringify(A)===JSON.stringify(t.xs)&&JSON.stringify(B)===JSON.stringify(t.ys),"path words");
 let cx=[...p];cx[4]+="0".repeat(c.pad);let cy=[...q];if(inc){cy[0]+=cy[1];cy[2]+=cy[3]}cy[4]+="0".repeat(t.opad);
 assert(JSON.stringify(cx)===JSON.stringify(t.cx)&&JSON.stringify(cy)===JSON.stringify(t.cy),"target words");checkBridge(A,cx,t.bx);checkBridge(B,cy,t.by);
 }
 return {histories:H.length,finitePaths:c.prefix.length,phases:c.transitions.length,cells:c.prefix.reduce((n,p)=>n+p.x.length,0)+c.transitions.reduce((n,t)=>n+t.parts.reduce((m,p)=>m+p.x.length,0),0)};
}
module.exports={check};
if(require.main===module){const c=JSON.parse(require("fs").readFileSync(process.argv[2],"utf8"));console.log("PASS",JSON.stringify(check(c)))}
