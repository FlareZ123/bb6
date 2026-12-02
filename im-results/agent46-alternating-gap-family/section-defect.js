"use strict";
function sectionDefect(f,G){
 if(f!=="0LC"&&f!=="0LE")throw Error("bad variant");
 let i=0,rem=G[0]?.[1]??0n,front=null,V=[],cost=0n,a,D=1,pre=[],delta=0,gate=null,gates={};
 const push=(O,s,n=1n)=>{if(n<0n||s<0)throw Error("negative run");if(!n)return;let z=O.at(-1);if(z&&z[0]===s)z[1]+=n;else O.push([s,n])};
 const v=(r,d=1,n=1n)=>{if(!n)return;if(n<0n)throw Error("negative right token count");let z=V.at(-1);if(z&&z[0]===r&&z[1]===d)z[2]+=n;else V.push([r,d,n])};
 const q=()=>v(1,D);
 const peek=()=>front===null?G[i]?.[0]:front;
 function pop(){if(front!==null){let g=front;front=null;return g}let g=peek();if(g!==undefined){if(--rem===0n){i++;rem=G[i]?.[1]??0n}}return g}
 function run(){let n=0n;if(front!==null){let g=front;front=null;n=1n;if(G[i]?.[0]!==g)return n}n+=rem;if(rem){i++;rem=G[i]?.[1]??0n}return n}
 const hit=(t,n=1n)=>{let key=t===undefined?-1:t;gates[key]=(gates[key]??0n)+n;gate=key};
 const finish=(g,k)=>{if(g===k){pop();return true}delta=-k-1;return false};
 v(1,0);
 while(true){
  let g=peek();
  if(g===3){let n=run();q();v(1,1,2n*n-1n);D=1;cost+=4n*n;continue}
  g=pop();let t=peek();
  if(g===2){
   let k=0n;if(t===1){k=run();t=peek()}
   q();v(1,1,k);D=1;
   if(t===0){pop();v(2);cost+=9n+4n*k;if(peek()===0){pop();continue}delta=-1;a=1;break}
   v(1,1,2n);cost+=8n+4n*k;if(t===2){pop();continue}delta=-3;a=1;break
  }
  if(g===0){a=2;cost+=3n;break}
  if(g===undefined||g>=4){if(g!==undefined)pre.push(g-4);q();v(1);D=1;a=1;cost+=4n;break}
  if(g!==1)throw Error("bad gap");
  let k=0n;if(f==="0LC"&&t===2){k=run();hit(2,k);t=peek()}
  cost+=3n+3n*k;
  if(t===0)return {G:null,cost,gate,gates,haltGate:0};
  hit(t);
  if(f==="0LC"){
   if(t===undefined||t>=4){
    let m=finish(t,4);cost+=4n;q();v(1);v(1,2,k+1n);D=1;
    if(m)continue;a=1;break
   }
   pop();
   if(t===1){cost+=3n;q();v(1);v(1,2,k);D=1;a=1;break}
   if(t!==3)throw Error("bad F");
   cost+=4n;
   let j=0n;if(peek()===1)j=run();cost+=4n*j;
   q();v(1);let m;
   if(peek()===0){
    pop();m=finish(peek(),0);cost+=5n;
    if(j===0n){v(1,2,k);v(2,2)}
    else{v(1,2,k+1n);v(1,1,j-1n);v(2)}
   }else{m=finish(peek(),2);cost+=4n;v(1,2,k+1n);v(1,1,j+1n)}
   D=1;if(m)continue;a=1;break
  }else{
   if(t===undefined||t>=2){
    cost+=2n;q();if(t===2){pop();v(1);D=2;continue}
    // Normalize A0 with first run 1 and gap2, second run1.
    if(t!==undefined){pop();front=t-3}cost+=6n;v(2);D=1;continue
   }
   pop();cost+=2n;
   let j=0n;if(peek()===1)j=run();cost+=4n*j;
   q();v(1);let m;
   if(peek()===0){
    pop();m=finish(peek(),0);cost+=5n;
    if(j===0n)v(1);
    else if(j===1n)v(2,2);
    else{v(1,2);v(1,1,j-2n);v(2)}
   }else{m=finish(peek(),2);cost+=4n;v(1,2);v(1,1,j)}
   D=1;if(m)continue;a=1;break
  }
 }
 // Consume near-to-far right tokens, accumulating chronological left pushes.
 let O=[];
 function take(n=1n){let z=V.at(-1);if(!z||n>z[2])throw Error("right take");let [r,d]=z;z[2]-=n;if(!z[2])V.pop();return [r,d]}
 while(V.length){
  let [b,e,n]=V.at(-1);
  if(D===1&&b===1&&e===1&&a===2&&n>=2n){let k=n/2n;take(2n*k);push(O,3,k);cost+=6n*k;continue}
  if(D===1&&b===1&&e===2&&a===1){take(n);push(O,2,n);cost+=5n*n;continue}
  if(D===1&&b===2&&e===1&&a===3&&n>=2n){let k=n/2n;take(2n*k);push(O,2,2n*k);cost+=16n*k;continue}
  take();
  if(D===1){
   if(b===1){push(O,a+1);cost+=BigInt(a+4)}
   else{push(O,a-1);push(O,0,BigInt(b-2));push(O,2);cost+=BigInt(a+9*b-5)}
  }else if(D===2&&a>=2){
   push(O,a-2);push(O,0,BigInt(b));push(O,2);cost+=BigInt(a+9*b+10)
  }else throw Error("un-normalized right gap");
  if(e===0){if(V.length)throw Error("bad far marker");a=1;D=0}
  else if(e===1){let [r,d]=take();a=r+1;D=d}
  else if(e===2){a=1;D=1}
  else throw Error("invalid gap");
 }
 if(a===1)cost+=6n;
 else{push(O,a-2);push(O,2);cost+=BigInt(a+16)}
 O.reverse();
 for(const s of pre)push(O,s);
 if(delta&&peek()!==undefined)push(O,pop()+delta);
 if(front!==null){push(O,pop())}
 if(i<G.length){push(O,G[i][0],rem);for(let j=i+1;j<G.length;j++)push(O,...G[j])}
 return {G:O,cost,gate,gates}
}
function pack(G){let R=[];for(const x of G){if(R.at(-1)?.[0]===x)R.at(-1)[1]++;else R.push([x,1n])}return R}
function sim(f,G,lim=100000){const tm=("1RB0LC0RC0RB1LD0RE0LE0LF1LA0LB"+f+"---").match(/.../g),T=new Set();let p=0,q=0,cost=0,a=-1,gates={};for(const g of G){a-=g;T.add(a);a--}for(const x of [0,1,3])T.add(x);while(cost<lim){const b=+T.has(p),s=tm[2*q+b];if(s==="---")return {G:null,cost:BigInt(cost),gates};if(q===5&&b===0){let t=0,j=p;while(j>=a&&!T.has(j)){t++;j--}if(j<a)t=-1;gates[t]=(gates[t]??0n)+1n}
 if(s[0]==="1")T.add(p);else T.delete(p);p+=s[1]==="R"?1:-1;q=s.charCodeAt(2)-65;cost++;
 if(q===0&&T.has(p)&&T.has(p+1)&&!T.has(p+2)&&T.has(p+3)&&[...T].every(x=>x<=p+3)){
 let L=[],ls=[...T].filter(x=>x<p).sort((a,b)=>b-a),u=p-1;for(const x of ls){L.push(u-x);u=x-1}return {G:pack(L),cost:BigInt(cost),gates}
 }
}throw Error("timeout")}
const ser=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
module.exports={sectionDefect,pack,sim,ser};
