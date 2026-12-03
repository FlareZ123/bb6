const T="1RB1LF1RC0RB0RD1RA0RE0LE1LC---1LA0LF".match(/.../g);
const assert=(p,msg)=>{if(!p)throw Error(msg)};
function step(a,h,s){let b=+a.has(h),m=T[s*2+b];assert(m!=="---","E1");if(m[0]==="1")a.add(h);else a.delete(h);return [h+(m[1]==="R"?1:-1),m.charCodeAt(2)-65]}
const enc=(n,p)=>{let a=new Set(),j=0;for(let i=0;i<4;i++)if(p[i]==="1")a.add(i);while(n){if(n%2){a.add(-2*j-2);a.add(6+3*j)}n=Math.floor(n/2);j++}return a};
const eq=(a,b)=>a.size===b.size&&[...a].every(x=>b.has(x));
function run(a){let h=0,s=0;for(let i=1;i<1000;i++){[h,s]=step(a,h,s);if(s===0&&h===0)return i}throw Error("no return")}
let a=new Set(),h=0,s=0,q=[];for(let i=0;i<52;i++){q.push("ABCDEF"[s]+Number(a.has(h)));[h,s]=step(a,h,s)}assert(h===-2&&s===0&&eq(new Set([...a].map(x=>x+2)),enc(1,"0100")),"entry");
let t=52;
for(let n=1;n<=8192;n++){let a=enc(n,"0100");let u=run(a);assert(u===16&&eq(a,enc(n,"1101")),"H J");let k=0,j=n;while(j%2){k++;j=Math.floor(j/2)}let v=run(a);assert(v===26+10*k&&eq(a,enc(n+1,"0100")),"J H");assert(t===52*n+10-10*n.toString(2).replace(/0/g,"").length,"clock");t+=u+v}
console.log(JSON.stringify({q,checked:8192,terminalTime:t},null,2));
