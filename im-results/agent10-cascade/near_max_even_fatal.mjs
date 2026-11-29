// Exact finite certificate for the final-even branch, gap 0<=g<=12.
// Run near_max_direct_fatal.mjs too: its certified logarithmic lower bound
// is shared by the analytic reduction in NearMaxEvenFatal.md.
const assert=(p,m)=>{if(!p)throw Error(m)};
const S=10n**100n;
function lnRat(a,b){
  assert(b<=a&&a<=2n*b,"log ratio");
  const u=a-b,v=a+b;let p=S*u/v,sum=0n;
  for(let i=0;i<120;i++){sum+=p/BigInt(2*i+1);p=p*u*u/(v*v)}
  return [2n*sum,2n*sum+1000n]
}
assert(3n**241n>3n*S,"series tail");
const [l2,u2]=lnRat(2n,1n),[l,u]=lnRat(3n,2n);
const F=2**40,inc=643173071355;
assert(l*BigInt(F)/u2===BigInt(inc)&&
  (u*BigInt(F)+l2-1n)/l2===BigInt(inc+1),"log2(3) bracket");
assert(8n*5n*10n**18n*2n*10n**16n*10n**6n<2n**140n,"precision loss");
const gap=new Int8Array(32768);gap.fill(-1);
for(let g=0;g<=12;g++)for(let d=6*2**g+1;d<8*2**g;d+=2)gap[d]=g;
const inv3=2863311531;
assert((Math.imul(inv3,3)>>>0)===1,"inverse of 3");
let inv=1,f=0,base=0,raw=0,full=[];
const mask=(1n<<60n)-1n;
function pow3(t){
  let b=3n,r=1n;
  while(t){if(t%2)r=r*b&mask;b=b*b&mask;t=Math.floor(t/2)}
  return r
}
for(let T=1;T<2000000;T++){
  inv=Math.imul(inv,inv3)>>>0;
  f+=inc;base++;if(f>=F){f-=F;base++}
  let N=base+3,r=Math.imul(2*N-3,inv)>>>0,delta=(2*inv)>>>0;
  for(let j=0;j<16;j++,N++,r=(r+delta)>>>0){
    if(N<200||N>=2000000||r>=32768||gap[r]<0||T-1+gap[r]>=N-4)continue;
    raw++;
    if((BigInt(r)*pow3(T)&mask)===BigInt(2*N-3))full.push({T,N,d:r,g:gap[r]})
  }
}
assert(raw===88&&full.length===0,"large-level filter");
const hits=[];
for(let T=1;T<200;T++)for(let d=7;d<32768;d+=2){
  if(gap[d]<0)continue;
  const x=BigInt(d)*3n**BigInt(T),k=T-1+gap[d],len=x.toString(2).length;
  for(let N=Math.max(5,len);N<=Math.min(199,len+2);N++){
    const L=N-4,v=BigInt(2*N-3),p=1n<<BigInt(N);
    if(k>=L||x<(p>>1n)-BigInt(2*L+3)||x>=p-v)continue;
    const diff=p+v-x;if(diff%v)continue;
    const b=diff/v;if(b<4n||(b&(b-1n)))continue;
    hits.push({T,N,d,g:gap[d],k,L,w:b.toString(2).length-1})
  }
}
assert(JSON.stringify(hits)===JSON.stringify([
  {T:1,N:8,d:55,g:3,k:3,L:4,w:3},
  {T:1,N:13,d:1757,g:8,k:8,L:9,w:7},
  {T:2,N:13,d:831,g:7,k:8,L:9,w:5},
  {T:2,N:14,d:1801,g:8,k:9,L:10,w:3}
]),"small-level roster");
console.log(JSON.stringify({raw,full,hits},null,2));
