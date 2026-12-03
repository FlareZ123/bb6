// Exact H023 counter compression from the local source-proved H023/Double rules.
// Node.js >= 18, no dependencies. Counts are BigInt; explicit gate cap is intentional.
"use strict";
const literal="1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB";
const table=literal.replaceAll("_","").match(/.{3}/g).map(s=>s==="---"?null:[s.charCodeAt(2)-65,BigInt(s[0]),s[1]==="R"?-1:1]);
function assert(ok,msg){if(!ok)throw Error(msg)}

function bitlen(x){return x===0n?0:x.toString(2).length}

function v2(x){return bitlen(x&-x)-1}

function rep(k,b){return BigInt(b)*((1n<<BigInt(2*k))-1n)/3n}

function pairs(x,b){if((x&3n)!==BigInt(b))return 0;let k=(bitlen(x)+3)>>1;return v2(x^rep(k,b))>>1}

function step(l,a,r){
 if(!a){
  if(r&1n){let k=pairs(r,1);if(k)return [(l<<BigInt(2*k))|rep(k,2),0,r>>BigInt(2*k),2*k];return [(l<<2n)|2n,Number(r>>1n&1n),r>>2n,2]}
  let k=pairs(l,2);l>>=BigInt(2*k);r=((r>>1n)<<BigInt(2*k+2))|((1n<<BigInt(2*k+2))-1n);
  if(l&1n)return [(l>>1n)<<1n,Number(r&1n),r>>1n,4+2*k];
  if(l&4n)return [null,6+2*k];
  return [l>>5n,Number(l>>4n&1n),(r<<4n)|12n|(1n-(l>>3n&1n)),7+2*k]
 }
 if(r&1n){let k=pairs(l,2);if(k)return [l>>BigInt(2*k),1,(r<<BigInt(2*k))|rep(k,1),4*k];return [l>>2n,Number(l>>1n&1n),(r<<2n)|(1n-(l&1n)),4]}
 let k=v2((r>>1n)+1n)+1;return [l<<BigInt(k),1,(r>>BigInt(k))^1n,3*k]
}

function move(c){let [q,a,l,r]=c;const tr=table[2*q+a];if(!tr)return null;let [p,w,d]=tr;return d===1?[p,Number(r&1n),2n*l+w,r>>1n]:[p,Number(l&1n),l>>1n,2n*r+w]}

function shape(r){if(!r)return null;let z=v2(r);r>>=BigInt(z);let p=pairs(r,1);r>>=BigInt(2*p);let m=v2(r+1n);if(r===0n&&p>0){p--;m=1;r=1n}return r===(1n<<BigInt(m))-1n?[BigInt(z),BigInt(p),BigInt(m)]:null}

function egate(z,k,max=500000){assert(z>=2n&&k>=4n,"invalid E gate");assert(z+k<=1000000n,"explicit tape cap");let c=[4,0,rep(Number(k),2)<<BigInt(z-1n),63n],t=0n;while(c[0]!==3){c=move(c);assert(c,"unexpected entry halt");t++}let [,a,l,r]=c;for(let i=0;i<max;i++){if(!l&&!a){let sh=shape(r);if(sh&&sh[2]>0n&&(sh[0]===0n||sh[0]===2n&&sh[2]%2n))return {shape:sh,t,i}}let o=step(l,a,r);if(o[0]===null)return {halt:t+BigInt(o[1]),i};[l,a,r]=o;t+=BigInt(o[3])}return {timeout:max}}

function consume(p,h){return 6n*h*h+(6n*p+4n)*h}

function plain(p,m){
 assert(p>=0n&&m>0n,"bad plain root");
 let t=0n;
 if(m%2n){let h=(m-1n)/2n;t+=consume(p,h);p+=2n*h;t+=4n*p+11n;m=2n*p+6n;p=1n}
 let h=(m-2n)/2n;t+=consume(p,h);p+=2n*h;t+=2n*p+25n;
 if(p===0n){const out=plain(1n,5n);return {J:out.J,t:t+out.t}}
 return {J:p-1n,t}
}

function good([z,p,m]){
 if(z===0n)return plain(p,m);
 assert(z===2n&&m%2n===1n,"bad zero root");
 let t=31n;
 if(p%2n){t+=7n*(p+1n);if(m===1n)return {J:p+3n,t:t+23n};t+=4n*p+24n;const out=plain(p+6n,m-1n);return {J:out.J,t:t+out.t}}
 if(m===1n){t+=7n*p+2n*(p+4n)+25n;const out=plain(1n,2n*p+16n);return {J:out.J,t:t+out.t}}
 return {E:[m-1n,p+4n],t:49n+7n*p+3n*m}
}

function counter(J){
 let j=J,r=2n,s=0,t=0n;
 while(j>2n*r){t+=9n*r*r+27n*r+16n;j-=2n*r+1n;r=3n*r+2n;s++}
 let h=j/2n;
 if(j===2n*r){t+=9n*r*r+27n*r+16n;return {shape:[0n,1n,6n*r+5n],t,s,j,r}}
 if(j%2n){t+=9n*h*h+33n*h+24n;return {shape:[0n,4n+3n*h,2n*r-2n*h-1n],t,s,j,r}}
 t+=9n*h*h+33n*h+16n;
 return {shape:[2n,2n+3n*h,2n*r-2n*h-1n],t,s,j,r}
}

function C(J){return [3,0,rep(Number(J),1)+(1n<<(2n*J)),1n+(31n<<2n)]}

function U(p,m){return rep(Number(p),1)+(((1n<<m)-1n)<<(2n*p))}

function checkHazard(){
 let J=1461n,o=counter(J),g=good(o.shape);
 assert(o.t===1845444n&&g.t===9978n&&g.E[0]===714n&&g.E[1]===1116n,"counter gate");
 const e=egate(...g.E);assert(e.halt===715682n,"gate halt");
 let c=C(J),end=o.t+g.t+e.halt;
 for(let n=0n;n<end;n++){
  if(n===o.t)assert(c[0]===3&&c[1]===0&&c[2]===0n&&c[3]===4n*U(o.shape[1],o.shape[2]),"zero root");
  if(n===o.t+g.t)assert(c[0]===4&&c[1]===0&&c[2]===(rep(Number(g.E[1]),2)<<(g.E[0]-1n))&&c[3]===63n,"E gate");
  let d=move(c);if(!d){assert(n+1n===end&&c[0]===1&&c[1]===1,"halt query");return {J,query:end}}
  c=d
 }
 throw Error("not halted")
}

function trace(n=15,max=500000){
 let seed=plain(1n,1n),J=seed.J,t=3n+seed.t,rows=[];
 for(let i=0;i<n;i++){
  const row={i,J,t,edges:[]};rows.push(row);
  let o=counter(J);t+=o.t;let g=good(o.shape);t+=g.t;
  while(g.E){let z=egate(...g.E,max);row.edges.push({E:g.E,at:t,...z});if(z.halt)return {rows,halt:t+z.halt};if(!z.shape)return {rows,blocked:g.E};t+=z.t;g=good(z.shape);t+=g.t}
  J=g.J
 }
 return {rows,J,t}
}

function stringify(x){return JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v,2)}

function gateSweep(s,max=500000){
 let r=3n**BigInt(s+1)-1n,out={safe:0,halt:[],timeout:[]};
 for(let h=0n;h<r;h+=2n){let E=[2n*r-2n*h-2n,6n+3n*h],z=egate(...E,max);if(z.halt)out.halt.push({h,E,...z});else if(z.timeout)out.timeout.push({h,E,...z});else out.safe++}
 return out
}

if(require.main===module){let mode=process.argv[2]||"hazard";if(mode==="hazard")console.log(stringify(checkHazard()));else if(mode==="trace")console.log(stringify(trace(Number(process.argv[3]||15),Number(process.argv[4]||500000))));else if(mode==="sweep")console.log(stringify(gateSweep(Number(process.argv[3]||5))));else throw Error("mode: hazard | trace | sweep");}
module.exports={counter,good,plain,egate,trace,checkHazard,gateSweep,step,move,shape,C,U};
