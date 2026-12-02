'use strict';
// Differential-test the one-prefix update against both explicit finite lifts.
const {buildFinite}=require('./generate-finite-rope.cjs');
function run(us){let y=0n,b=0n,o=[];for(let u of us){let z=y+u,e=z%2n;y=(z-2n+5n*e)/2n;b+=z-y;if(!e){o.push(b);b=0n}}return {y,b,o}}
function check(us,u){const a=run(us),b=run(us.concat([u])),z=a.y+u;
 const want=z%2n?a.o:a.o.concat([a.b+(z+2n)/2n]);
 if(want.length!==b.o.length||want.some((v,i)=>v!==b.o[i]))throw Error('adjacency');}
let s=12345n;function rand(n){s=(s*48271n)%2147483647n;return s%n}
for(let i=0;i<10000;i++){let us=Array.from({length:Number(rand(30n))},()=>5n+rand(1000n));check(us,5n+rand(1000n))}
for(const [k,d,tail] of [[3291515700n,32,101462065374n],[397086068107004743n,60,4999696178413100631n]]){
 const q=buildFinite(k,d,()=>{},300000);
 if(q.finalExtra!==String(tail)||!q.empty||!q.live)throw Error('horizon mismatch');
 console.log(JSON.stringify({k:q.k,depth:d,finalExtra:q.finalExtra,sourceRows:q.sourceRows,maxNodes:Math.max(...q.rows.map(x=>x.nodes)),transfers:q.transfers,words:q.words}));
}
console.log('PASS 10000 exact differential cases and two adjacent candidates');
