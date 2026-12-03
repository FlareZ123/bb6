// H023 arbitrary-tail arithmetic acceleration; BigInt, no expanded tapes.
"use strict";
const {Guard,Word,dstep,goodShape}=require('./rle_return.js');
const min=(a,b)=>a<b?a:b;
function u(g,p,m,z=0n){return new Word().prepend(g,1,0,m).prepend(g,1,1,2n*p).prepend(g,0,0,z)}
function parse(g,r){if(!r.n.length)return null;let x=r.clone(),z=x.run(0);x.drop(g,z);let p=x.pair(g,1);x.drop(g,2n*p);let m=x.run(1);
 if(m===0n&&p>0n&&!x.n.length){p--;m=1n;return [z,p,m]}
 if(m===null||m===0n)return null;x.drop(g,m);return x.n.length?null:[z,p,m]}
function es(g,l,r){
 let k=l.pair(g,0);l.drop(g,2n*k);r.prepend(g,1,0,2n*k);
 if(l.b){l.drop(g,1n).prepend(g,0,0,1n);let a=r.b;r.drop(g,1n);return [l,a,r,2n*k+1n]}
 if(l.peek(g,2))return [l,null,r,2n*k+3n];
 let b=l.peek(g,3),a=l.peek(g,4);l.drop(g,5n);r.bits(g,[1-b,0,1,1]);return [l,a,r,2n*k+4n]}
function ct(p,h){return 9n*h*h+(6n*p+9n)*h}
function oddDrain(j,p,m){
 let r=(m-1n)/2n,t=0n;
 while(j>2n*r){t+=ct(p,r)+4n*(p+3n*r)+12n;j-=2n*r+1n;r=p+3n*r+1n;p=1n}
 if(j===2n*r)return [0n,1n,2n*(p+3n*r)+3n,t+ct(p,r)+4n*(p+3n*r)+12n];
 let h=j/2n;return [j%2n?0n:2n,p+3n*h+(j%2n?3n:1n),2n*r-2n*h-1n,t+ct(p,h)+6n*(p+3n*h)+(j%2n?18n:10n)]
}
function fast(g,l,a,r){
 if(a&&r.b===0&&r.d===1){
  let h=r.pair(g,0)/2n;
  if(h){l.prepend(g,0,1,4n*h);r.drop(g,4n*h);return [l,1,r,14n*h,'transfer']}
 }
 if(!a){let sh=parse(g,r);
 if(sh){let [z,p,m]=sh,zz=l.run(0);
 if(!z){
  if(l.b&&l.d===1){
   let j=(l.n[0]-1n)/2n;
   if(m%2n){let [z,p1,m1,t]=oddDrain(j,p,m);l.drop(g,2n*j+2n);return [l,0,u(g,p1,m1,z),t,'odd-counter']}
   if(m>=4n){let h=min(j/2n,(m-2n)/2n);if(h){l.drop(g,4n*h);return [l,0,u(g,p+3n*h,m-2n*h),ct(p,h),'even-counter']}
    if(j<=1n){l.drop(g,2n*j+2n);return [l,0,u(g,p+(j?3n:1n),m-2n,j?0n:2n),6n*p+(j?18n:10n),'counter-edge']}}
  }
  if(m>=3n&&(zz===null||zz>=2n)){let h=(m-1n)/2n;if(zz!==null)h=min(h,zz/2n);l.drop(g,2n*h);return [l,0,u(g,p+2n*h,m-2n*h),6n*h*h+(6n*p+4n)*h,'zero-consume']}
  if(m===2n&&p>=1n){l.prepend(g,1,0,1n).prepend(g,1,1,2n*(p-1n));return [l,0,u(g,1n,5n),2n*p+25n,'double']}
  if(m===1n){let out=es(g,l,u(g,0n,2n*p+4n));out[3]+=4n*p+7n;out[4]='single';return out}
 }else if(z===2n&&(zz===null||zz>=7n)){
  l.drop(g,7n);let k=p+4n+(p%2n),t=31n+7n*(p+(p%2n));
  if(p%2n&&m===1n){l.prepend(g,1,0,1n).prepend(g,1,1,2n*(k-2n));return [l,0,u(g,1n,5n),t+23n,'zero-odd-double']}
  l.prepend(g,0,1,2n*k);
  if(p%2n)return [l,1,u(g,0n,m-1n),t,'zero-odd-transfer'];
  l.prepend(g,0,0,m-1n);let out=es(g,l,u(g,0n,6n));out[3]+=t+3n*m+18n;out[4]='zero-even-transfer';return out;
 }
 }}
 let [aa,t]=dstep(g,l,a,r);return [l,aa,r,t,'base'];
}
function gate(z,k,max=1000000,stats=false){
 let g=new Guard(),l=new Word().prepend(g,0,1,2n*k).prepend(g,0,0,z),r=u(g,0n,6n);
 let [ll,a,rr,t]=es(g,l,r);l=ll;r=rr;let counts={};
 for(let i=0;i<max;i++){
  if(a===null)return {halt:t,i,counts};
  let sh=goodShape(g,l,a,r);if(sh)return {shape:sh,t,i,counts};
  let [x,b,y,c,kind]=fast(g,l,a,r);l=x;a=b;r=y;t+=c;if(stats)counts[kind]=(counts[kind]||0)+1;
 }
 return {timeout:max,t,counts,state:{l,a,r}};
}
function check(ref){let g=new Guard(),counts={},n=0;
 function trial(l,a,r){
  let c=[3,a,l.int(),r.int()],o=fast(g,l,a,r),[x,b,y,t,kind]=o;
  counts[kind]=(counts[kind]||0)+1;n++;
  for(let i=0n;i<t;i++){c=ref.move(c);if(!c){if(i+1n!==t||b!==null)throw Error('halt '+kind);return}}
  if(b===null||c[0]!==3||c[1]!==b||c[2]!==x.int()||c[3]!==y.int())throw Error('mismatch '+kind+' '+JSON.stringify([c,[3,b,x.int(),y.int()],t],(_,v)=>typeof v==='bigint'?v.toString():v));
 }
 for(let p=0n;p<9n;p++)for(let m=1n;m<9n;m++)for(let j=0n;j<10n;j++){
  let tail=Word.fromInt((p*37n+m*11n+j*19n)%64n);
  trial(tail.clone().prepend(g,0,0,j),0,u(g,p,m));
  trial(tail.clone().prepend(g,0,0,1n).prepend(g,1,0,1n).prepend(g,1,1,2n*j),0,u(g,p,m));
  trial(tail.clone().prepend(g,0,0,j),0,u(g,p,m,2n));
 }
 return {n,counts}
}
module.exports={u,parse,es,fast,gate,check,oddDrain};
if(require.main===module){let ref=require('./counter_return.js');let m=process.argv[2]||'check';let o=m==='check'?check(ref):gate(BigInt(process.argv[3]),BigInt(process.argv[4]),Number(process.argv[5]||1000000),true);console.log(JSON.stringify(o,(_,v)=>typeof v==='bigint'?v.toString():v,2))}
