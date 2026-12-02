"use strict";
function section1LC(G){
 let i=0,rem=G[0]?.[1]??0n,V=[],vl=0n,cost=0n,a,pre=[],delta=0,gate=null,gates={};
 const push=(O,s,n=1n)=>{if(n<0n||s<0)throw Error("negative run");if(!n)return;let z=O.at(-1);if(z&&z[0]===s)z[1]+=n;else O.push([s,n])};
 const v=(s,n=1n)=>{push(V,s,n);vl+=n},peek=()=>G[i]?.[0];
 function pop(){let g=peek();if(g!==undefined){if(--rem===0n){i++;rem=G[i]?.[1]??0n}}return g}
 function run(){let n=rem;if(n){i++;rem=G[i]?.[1]??0n}return n}
 const hit=(t,n=1n)=>{let key=t===undefined?-1:t;gates[key]=(gates[key]??0n)+n;gate=key};
 const finish=(g,k)=>{if(g===k){pop();return true}delta=-k-1;return false};
 // B with right b00(10)^extra T. T begins 1, baseAppend reverses its run list.
 function bscan(extra,baseAppend){
  let j=0n;if(peek()===1)j=run();
  cost+=4n*j;
  const J=j+extra;
  if(peek()===0){
   pop();const m=finish(peek(),0);cost+=5n;
   if(J===0n)baseAppend(true);
   else{baseAppend(false);v(1,J-1n);v(2)}
   return m;
  }
  const m=finish(peek(),2);cost+=4n;baseAppend(false);v(1,J+1n);return m
 }
 v(1);
 while(true){
  let g=peek();
  if(g===3){let n=run();v(1,2n*n);cost+=4n*n;continue}
  g=pop();let t=peek();
  if(g===2){
   let k=0n;if(t===1){k=run();t=peek();v(1,k)}
   if(t===0){pop();v(1);v(2);cost+=9n+4n*k;if(peek()===0){pop();continue}delta=-1;a=1;break}
   v(1,3n);cost+=8n+4n*k;if(t===2){pop();continue}delta=-3;a=1;break
  }
  if(g===0){a=2;cost+=3n;break}
  if(g===undefined||g>=4){if(g!==undefined)pre.push(g-4);v(1,2n);a=1;cost+=4n;break}
  if(g!==1)throw Error("bad gap");
  let k=0n;if(t===2){k=run();hit(2,k);t=peek()}
  cost+=3n+3n*k;
  if(t===0)return {G:null,cost,gate,gates,haltGate:0};
  hit(t);
  if(t===undefined||t>=4){
   let m=finish(t,4);
   cost+=4n;v(1,2n);v(2,k+1n);
   if(m)continue;a=1;break
  }
  pop();let m;
  if(t===3){
   cost+=4n;
   m=bscan(0n,(merge)=>{v(1,2n);v(2,k+(merge?0n:1n));if(merge)v(3)});
  }else if(t===1){
   cost+=3n;
   const baseAppend=()=>{v(1,2n);v(2,k)};
   if(peek()===0){
    pop();cost+=4n;m=bscan(1n,baseAppend);
   }else{
    m=finish(peek(),1);cost+=4n;baseAppend();v(1);
   }
  }else throw Error("bad F");
  if(m)continue;a=1;break;
 }
 let O=[],pending=0,even=vl%2n===0n;
 if(even){push(O,2);push(O,0);cost+=18n}else cost+=6n;
 function pair(b,c){if(b===1){push(O,c+2);cost+=BigInt(c+5)}else{push(O,2);push(O,0,BigInt(b-2));push(O,c);cost+=BigInt(c+9*b-4)}}
 for(let j=0;j<V.length;j++){
  const [s,nn]=V[j];let n=nn-(even&&j===0?1n:0n);
  if(pending&&n){pair(pending,s);pending=0;n--}
  let pairs=n/2n;
  if(pairs){if(s===1){push(O,3,pairs);cost+=6n*pairs}else if(s===2){push(O,2,2n*pairs);cost+=16n*pairs}else{throw Error("unexpected adjacent run3")}}
  if(n%2n)pending=s;
 }
 if(!pending)throw Error("decoder parity");
 if(pending===1){push(O,a+1);cost+=BigInt(a+4)}else{push(O,2);push(O,0,BigInt(pending-2));push(O,a-1);cost+=BigInt(a+9*pending-5)}
 for(const s of pre)push(O,s);
 if(delta&&peek()!==undefined)push(O,pop()+delta);
 if(i<G.length){push(O,G[i][0],rem);for(let j=i+1;j<G.length;j++)push(O,...G[j])}
 return {G:O,cost,gate,gates}
}
function pack(G){let R=[];for(const x of G){if(R.at(-1)?.[0]===x)R.at(-1)[1]++;else R.push([x,1n])}return R}
function sim(G,lim=100000){const tm=("1RB0LC0RC0RB1LD0RE0LE0LF1LA0LB1LC---").match(/.../g),T=new Set();let p=0,q=0,cost=0,a=-1,gates={};for(const g of G){a-=g;T.add(a);a--}for(const x of [0,1,3])T.add(x);while(cost<lim){const b=+T.has(p),s=tm[2*q+b];if(s==="---")return {G:null,cost:BigInt(cost),gates};if(q===5&&b===0){let t=0,j=p;while(j>=a&&!T.has(j)){t++;j--}if(j<a)t=-1;gates[t]=(gates[t]??0n)+1n}
 if(s[0]==="1")T.add(p);else T.delete(p);p+=s[1]==="R"?1:-1;q=s.charCodeAt(2)-65;cost++;
 if(q===0&&T.has(p)&&T.has(p+1)&&!T.has(p+2)&&T.has(p+3)&&[...T].every(x=>x<=p+3)){
 let L=[],ls=[...T].filter(x=>x<p).sort((a,b)=>b-a),u=p-1;for(const x of ls){L.push(u-x);u=x-1}return {G:pack(L),cost:BigInt(cost),gates}
 }
}throw Error("timeout")}
const ser=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
module.exports={section1LC,pack,sim,ser};
