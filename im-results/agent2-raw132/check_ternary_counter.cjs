// Exact literal diagnostics for TernaryCounter.md; no dependencies.
const T=["1RB1RC1RC1RA0RD0LF0RE0LE1LC---0RA1LF","1RB1RC1RC1RA0RD0LF0RE0LE1LC---0RB1LF"].map(s=>s.match(/.../g));
const assert=(p,msg)=>{if(!p)throw Error(msg)};
const norm=w=>w.replace(/a+$/,"");
function encode(w,m){let a=new Set();if(m)a.add(-1);for(let i=0;i<w.length;i++){let d="abcd".indexOf(w[i]);if(d&2)a.add(2*i);if(d&1)a.add(2*i+1)}return a}
function decode(a,m){assert([...a].every(x=>x>=0||(m&&x===-1)),"left tape");assert(!m||a.has(-1),"marker");let w="";for(let j=0;j<=Math.max(0,...a);j+=2)w+="abcd"[2*Number(a.has(j))+Number(a.has(j+1))];return norm(w)}
function primitive(a,h,s,m){let z=T[m][2*s+Number(a.has(h))];assert(z!=="---","E1 query");if(z[0]==="1")a.add(h);else a.delete(h);return [h+(z[1]==="R"?1:-1),z.charCodeAt(2)-65]}
function run(w,m){let a=encode(w,m),h=0,s=0;for(let t=1;t<=10000;t++){[h,s]=primitive(a,h,s,m);if(s===0&&h===0)return [decode(a,m),t]}throw Error("no return")}
function macro(w,m){let k=w.match(/^b*/)[0].length,p="d".repeat(k),x=w[k]||"a",y=w[k+1]||"a",tail=w.slice(k+2),out,c;
if(x==="d"){out=p+"c"+w.slice(k+1);c=4}
else if(x==="c"&&(y==="c"||y==="d")){out=p+(y==="c"?"ba":"bb")+tail;c=6}
else if(x==="a"&&y==="c"){out=p+"da"+tail;c=6}
else if(x==="a"&&y==="a"&&!tail.match(/[bcd]/)){out=p+"cc";c=14}
else throw Error("not in safe cases: "+w);
return [norm(out),4*k+c+2*m]}
let tails=[""];for(let i=0;i<3;i++)tails=tails.concat(tails.filter(w=>w.length===i).flatMap(w=>[..."abcd"].map(d=>w+d)));
let tested=0;
for(let m of [0,1])for(let k=0;k<=10;k++)for(let tail of tails)for(let core of ["d","cc","cd","ac"]){let w="b".repeat(k)+core+tail;assert(JSON.stringify(run(w,m))===JSON.stringify(macro(w,m)),"macro mismatch "+w);tested++}
for(let m of [0,1])for(let k=0;k<=10;k++){let w="b".repeat(k);assert(JSON.stringify(run(w,m))===JSON.stringify(macro(w,m)),"blank mismatch");tested++}
let a=new Set(),h=0,s=0;for(let i=0;i<15;i++)[h,s]=primitive(a,h,s,1);assert(h===1&&s===0&&a.size===2&&a.has(0)&&a.has(2),"2552 entry");
const counts=[];
for(let m of [0,1]){let w=m?"b":"",t=m?15:0,i=0;
for(let n=1;n<=8;n++){let target="d".repeat(2*n);while(w!==target){let [u,c]=macro(w,m);assert(/^(dd|cd|bb)*(cc|b|dcc|ccc|bac)?$/.test(u),"language failure "+u);w=u;t+=c;i++}
assert(t===(m?33:27)*(3**n-1)+4*n-(m?9:0),"time");assert(i===3*(3**n-1)-(m?2:0),"return count");counts.push([m,n,i,t]);}}
console.log(JSON.stringify({tested,counts},null,2));
