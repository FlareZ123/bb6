// Exact candidate A-to-A acceleration for Raw30/1LC/1LE hard F0.
// Tape sides are run-length lists, nearest cell first, with implicit zero tails.
// L includes scanned cell; R begins immediately to its right.
const tab="1RB0LC1RC0RF0RD1LC1LB1LE1LA1RE---0RE".match(/.../g);
function norm(a){let b=[];for(const [v,n] of a){if(!n)continue;if(b.length&&b.at(-1)[0]===v)b.at(-1)[1]+=n;else b.push([v,n]);}if(b.at(-1)?.[0]===0)b.pop();return b;}
function cons(a,...p){return norm([...p,...a]);}
function lead(a,b){return a[0]?.[0]===b?a[0][1]:(!a.length&&b===0?Infinity:0)}
function drop(a,n){let b=a.map(x=>x.slice());while(n&&b.length){if(b[0][1]>n){b[0][1]-=n;n=0;}else{n-=b.shift()[1]}}return b;}
function read(a){return a[0]?.[0]||0;}
function primitive(s){let {q,L,R,t}=s;let e=tab[2*q+read(L)];if(e==="---")return {...s,halt:true};let w=+e[0],j=e.charCodeAt(2)-65;return e[1]==="R"?{q:j,L:cons(drop(L,1),[read(R),1],[w,1]),R:drop(R,1),t:t+1n}:{q:j,L:drop(L,1),R:cons(R,[w,1]),t:t+1n};}
function macro(s){let {q,L,R,t}=s;if(q!==0)return primitive(s);
 if(!read(L)){let n=lead(R,1),T=drop(L,1);
  if(n===0)return primitive(s);
  if(n===1)return {...primitive(primitive(s)),halt:true};
  if(n>=4){let j=Math.floor((n-2)/2),S=drop(R,n+1);
   return {q:0,L:cons(T,[0,1],[1,j]),R:cons(S,[1,n-2*j],[0,1],[1,j]),t:t+BigInt(j)*(2n*BigInt(n)+5n-2n*BigInt(j))};}
  let S=drop(R,n+1);return {q:0,L:cons(T,[1,n-2],[0,2],[1,1]),R:cons(S,[1,1]),t:t+BigInt(n+2)};
 }
 let k=lead(L,1),T=drop(L,k+1);
 if(k>=2)return {q:0,L:T,R:cons(R,[1,k],[0,1]),t:t+BigInt(k+3)};
 let a=lead(T,1);return {q:0,L:drop(T,a+1),R:cons(R,[1,a+3]),t:t+BigInt(a+9)};
}
function main(limit=1000000){let s={q:0,L:[],R:[],t:0n};for(let i=0;i<limit&&!s.halt;i++)s=macro(s);return s}
return {macro,primitive,main,norm};
