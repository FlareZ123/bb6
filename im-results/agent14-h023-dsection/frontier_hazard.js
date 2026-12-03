// Exact literal certificate for the infinite H023 prepared halt family.
"use strict";
const {move,U,counter,good}=require('./counter_return.js');
const literal="1RB1RE_0RC---_1RD0RD_1LE0LF_1RA0LD_1LC1RB";
const table=literal.replaceAll("_","").match(/.{3}/g);
function assert(v,msg){if(!v)throw Error(msg)}
function prefix(){
 let c=[3,0,0n,U(1n,8n)],d=0,min=0,max=0;
 for(let i=0;i<715672;i++){
  const tr=table[2*c[0]+c[1]];assert(tr!=="---","premature halt");
  d+=tr[1]==="L"?1:-1;min=Math.min(min,d);max=Math.max(max,d);c=move(c);
  assert(c,"failed query")
 }
 assert(c[0]===3&&c[1]===0&&c[2]===0n&&c[3]===4n*U(248n,319n),"prefix endpoint");
 assert(d===-708&&min===-708&&max===109,"head envelope");
 return {successfulMoves:715672,d,min,max,root:[2,248,319]}
}
function family(s){
 s=BigInt(s);assert(s>=5n,"s>=5");let h=3n**(s+1n)-359n;
 let J=3n**(s+2n)-s-721n,k=3n**(s+2n)-1071n;
 let queries=81n*(9n**s-1n)/8n+27n*(3n**s-1n)/2n-2n*s+9n*h*h+54n*h+717906n;
 let o=counter(J),g=good(o.shape);
 assert(g.E[0]===714n&&g.E[1]===k&&o.t+g.t+715682n===queries,"family formula");
 return {s,J,k,queries}
}
function residues(m){
 // Finite sanity check only, not the proof of surjectivity for arbitrary modulus.
 let p=3n**7n%BigInt(m),s=5%m,seen=new Set(),a=new Set();
 while(!seen.has(p+":"+s)){seen.add(p+":"+s);a.add(Number((p-BigInt(s)-721n)%BigInt(m)+BigInt(m))%m);p=p*3n%BigInt(m);s=(s+1)%m}
 return a.size
}
function main(){let x=prefix(),rows=[5,6,7,10,20,50].map(family);for(let m=1;m<=400;m++)assert(residues(m)===m,"residue sanity "+m);return {prefix:x,family:rows,moduliChecked:400}}
module.exports={prefix,family,residues};
if(require.main===module)console.log(JSON.stringify(main(),(_,v)=>typeof v==='bigint'?v.toString():v,2));
