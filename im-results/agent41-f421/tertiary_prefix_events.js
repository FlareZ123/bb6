// F421 exact prefix-only tertiary event scheduler. BigInt throughout.
// Birth index is stable; range transforms act only on currently live rows.
// Run: node tertiary_prefix_events.js [K] [exponent]
class Tree {
  constructor(K){this.K=K;let n=1;while(n<K)n*=2;this.n=n;this.mn=Array(2*n).fill(null);this.ct=new Int32Array(2*n);this.A=Array(n).fill(1n);this.B=Array(n).fill(0n);this.C=Array(n).fill(0n);this.v=Array(n).fill(0n);this.c=Array(n).fill(0n)}
  apply(p,A,B,C){if(!this.ct[p])return;this.mn[p]=A*this.mn[p]+B;if(p>=this.n){this.v[p-this.n]=A*this.v[p-this.n]+C;return}this.B[p]=A*this.B[p]+B;this.C[p]=A*this.C[p]+C;this.A[p]=A*this.A[p]}
  push(p){if(p>=this.n)return;let A=this.A[p],B=this.B[p],C=this.C[p];if(A!==1n||B!==0n||C!==0n){this.apply(2*p,A,B,C);this.apply(2*p+1,A,B,C);this.A[p]=1n;this.B[p]=0n;this.C[p]=0n}}
  pull(p){let a=this.mn[2*p],b=this.mn[2*p+1];this.mn[p]=a===null?b:b===null?a:a<b?a:b;this.ct[p]=this.ct[2*p]+this.ct[2*p+1]}
  set(i,x,p=1,l=0,r=this.n){if(i<0||i>=this.K)throw Error("birth index");if(r-l===1){this.ct[p]=x?1:0;this.mn[p]=x?x.w:null;this.v[i]=x?x.v:0n;this.c[i]=x?x.c:0n;return}this.push(p);let m=(l+r)>>1;if(i<m)this.set(i,x,2*p,l,m);else this.set(i,x,2*p+1,m,r);this.pull(p)}
  get(i,p=1,l=0,r=this.n){if(r-l===1){if(!this.ct[p])throw Error("get deleted row");return {id:i,w:this.mn[p],v:this.v[i],c:this.c[i]}}this.push(p);let m=(l+r)>>1;return i<m?this.get(i,2*p,l,m):this.get(i,2*p+1,m,r)}
  range(lo,hi,A,B,C,p=1,l=0,r=this.n){if(hi<=l||r<=lo||!this.ct[p])return;if(lo<=l&&r<=hi){this.apply(p,A,B,C);return}this.push(p);let m=(l+r)>>1;this.range(lo,hi,A,B,C,2*p,l,m);this.range(lo,hi,A,B,C,2*p+1,m,r);this.pull(p)}
  small(out=[],p=1,l=0,r=this.n){if(!this.ct[p]||this.mn[p]>4n)return out;if(r-l===1){out.push(l);return out}this.push(p);let m=(l+r)>>1;this.small(out,2*p,l,m);this.small(out,2*p+1,m,r);return out}
  first(lo,hi,p=1,l=0,r=this.n){if(hi<=l||r<=lo||!this.ct[p])return -1;if(r-l===1)return l;let m=(l+r)>>1,z=this.first(lo,hi,2*p,l,m);return z>=0?z:this.first(lo,hi,2*p+1,m,r)}
  rows(out=[],p=1,l=0,r=this.n){if(!this.ct[p])return out;if(r-l===1){out.push({id:l,w:this.mn[p],v:this.v[l],c:this.c[l]});return out}this.push(p);let m=(l+r)>>1;this.rows(out,2*p,l,m);this.rows(out,2*p+1,m,r);return out}
}
function sparseStep(T,birth=null){
  const small=T.small();let f=1n,g=1n,j=1n,ra=0n,rb=0n,ca=0n,cb=0n,prev=0,deleted=0;
  function range(lo,hi){
    if(lo>=hi)return;let A=f*g;
    T.range(lo,hi,A,1n-2n*A-g-j,2n*A+g+j-2n);
    if(ra||rb||ca||cb){let i=T.first(lo,hi);if(i>=0){let x=T.get(i);x.v+=g*ra+rb;x.c+=ca+cb;T.set(i,x);ra=rb=ca=cb=0n}}
  }
  for(const i of small){
    range(prev,i);prev=i+1;let x=T.get(i),{w,v,c}=x;
    let va=f*(v+2n)+ra;
    if(w===2n){ra=va;ca+=c;f*=2n;T.set(i,null);deleted++;continue}
    let wa=f*(w-2n),an=c+ca;ra=ca=0n;
    if(wa===1n||wa===2n&&g===j){rb=g*(va+wa)+rb;cb+=an;g*=2n;if(wa===2n)j*=2n;T.set(i,null);deleted++;continue}
    T.set(i,{w:g*wa-g-j+1n,v:g*va+g+j+rb-2n,c:an+cb});rb=cb=0n;
  }
  range(prev,T.K);
  if(birth!==null)T.set(birth,{w:1n+2n*f*g+g+j,v:4n*f*g+g+j-2n+g*ra+rb,c:1n+ca+cb});
  return {small:small.length,deleted};
}
function simpleStep(xs,birth=null,zero=false){
  let f=1n,g=1n,j=1n,ra=0n,rb=0n,ca=0n,cb=0n,out=[];
  for(const {id,w,v,c} of xs){
    let va=f*(v+2n)+ra;
    if(w===2n){ra=va;ca+=c;f*=2n;continue}
    let wa=f*(w-2n),an=c+ca;ra=ca=0n;
    if(zero){out.push({id,w:wa+1n,v:va-2n,c:an});continue}
    if(wa===1n||wa===2n&&g===j){rb=g*(va+wa)+rb;cb+=an;g*=2n;if(wa===2n)j*=2n;continue}
    out.push({id,w:g*wa-g-j+1n,v:g*va+g+j+rb-2n,c:an+cb});rb=cb=0n;
  }
  if(birth!==null)out.push(zero?{id:birth,w:1n+2n*f,v:4n*f-2n+ra,c:1n+ca}:{id:birth,w:1n+2n*f*g+g+j,v:4n*f*g+g+j-2n+g*ra+rb,c:1n+ca+cb});
  return out;
}
function same(xs,ys){return xs.length===ys.length&&xs.every((x,i)=>x.id===ys[i].id&&x.w===ys[i].w&&x.v===ys[i].v&&x.c===ys[i].c)}
function build(K,check=false){let T=new Tree(K),xs=[{id:0,w:5n,v:4n,c:1n}],small=0;T.set(0,xs[0]);
  for(let i=1;i<K;i++){let e=sparseStep(T,i);small+=e.small;if(check){xs=simpleStep(xs,i);if(!same(T.rows(),xs))throw Error("birth mismatch "+i)}}
  return {T,small};
}
function skipTo(T,t,S,check=false,onEvent=null){let events=0,small=0,skips=0,xs=check?T.rows():null;
  while(t<S&&T.ct[1]){
    let k=(T.mn[1]-2n)/3n;if(k>S-t)k=S-t;
    if(k>0n){T.apply(1,1n,-3n*k,2n*k);t+=k;skips++;if(check)for(let x of xs){x.w-=3n*k;x.v+=2n*k}}
    if(t===S)break;
    let before=T.ct[1],e=sparseStep(T);events++;small+=e.small;t++;if(onEvent)onEvent(t,e.deleted);
    if(T.ct[1]>=before||e.deleted!==before-T.ct[1])throw Error("event must delete");
    if(check){xs=simpleStep(xs);if(!same(T.rows(),xs))throw Error("event mismatch "+t)}
  }
  return {t,events,small,skips,rows:T.rows()};
}
function run(K,exp,check=false,onEvent=null){let S=(1n<<BigInt(exp))-1n;
  if(BigInt(K-1)>S)throw Error("cutoff after target");
  let {T,small}=build(K,check),initial=T.ct[1],s=skipTo(T,BigInt(K-1),S,check,onEvent);
  let zero=simpleStep(s.rows,null,true);
  return {K,exp,initial,buildSmall:small,...s,zero};
}
function report(r){let show=x=>({id:x.id,wBits:x.w.toString(2).length,vBits:x.v.toString(2).length,c:x.c.toString(),wLo:(x.w&65535n).toString(),vLo:(x.v&65535n).toString()});
return {K:r.K,exp:r.exp,initial:r.initial,buildSmall:r.buildSmall,events:r.events,small:r.small,skips:r.skips,reached:r.t===((1n<<BigInt(r.exp))-1n),timeBits:r.t.toString(2).length,survivors:r.rows.length,zeroSurvivors:r.zero.length,first:r.zero.slice(0,12).map(show),last:r.zero.slice(-3).map(show)}}
if(typeof require!=="undefined"&&require.main===module){
 let K=Number(process.argv[2]||70000),exp=Number(process.argv[3]||8214);
 let r=run(K,exp);console.log(JSON.stringify(report(r)));
}
if(typeof module!=="undefined")module.exports={Tree,sparseStep,simpleStep,build,skipTo,run,report};
