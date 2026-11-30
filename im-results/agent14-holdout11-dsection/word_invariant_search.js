/*
 * H011 regular-language invariant synthesis, exploratory.
 * The candidate language is inferred from run/gap tokens of authentic
 * marker-five data, optionally collapsing consecutive stable 8/2 blocks.
 * Only an exhaustive inclusion L subset preimage(L) can prove closure;
 * observed samples never constitute a proof.
 */
"use strict";
const pre=(n,a)=>((a+1n)<<BigInt(n))-1n;
const bitlen=a=>a.toString(2).length, v2=a=>bitlen(a&-a)-1, ones=a=>v2(a+1n);
const pump=(n,b)=>{let p=1n<<BigInt(6*n);return p*b+15n*((p-1n)/63n)};
const pair=(n,b)=>{let p=1n<<BigInt(6*n);return p*b+60n*((p-1n)/63n)};
const flush=(n,b)=>n===0?16n*b+15n:4n*pump(n-1,256n*b+255n);
function parse(s,aug=true){
 let n=ones(s),r=s>>BigInt(n),g=r?v2(r):999,t=r>>BigInt(g===999?0:g),m=Math.floor(n/6);
 if(!n||n%2)throw Error("odd run "+n+"/"+g);
 if(aug&&n===8&&g===2){
   let k=Math.floor((bitlen(s)+9)/10),z=s^(255n*((1n<<BigInt(10*k))-1n)/1023n);
   if(z)k=Math.min(k,Math.floor(v2(z)/10));
   if(!(s>>BigInt(10*k)))k--;
   if(k>0&&(s>>BigInt(10*k))&1n){
     let[w,x]=parse(s>>BigInt(10*k));let p=1n<<BigInt(10*k);
     return[w,p*x+(w?1020n:975n)*(p-1n)/1023n];
   }
 }
 if(n%6===4&&g>=2){let b=r>>2n;return [0,aug?pump(m,16n*b+15n):pair(m,b)]}
 if(n%6===0&&g>=3)return [1,pair(m,r>>3n)];
 if(n%6===2&&g>=7&&(aug||m>=1))return [1,pair(m+1,r>>7n)];
 if(n%6===2&&g===4&&(aug||m>=1)){let[z,x]=parse(t);return [z,aug?(z?pair(m+1,x):pump(m+1,x)):(z?pair(m+1,x):pair(m,4n*x))]}
 if(n%6===2&&g===2&&(aug||m>=1)){let[z,x]=parse(t);return[z,aug?(z?flush(m,x):pump(m,16n*x+15n)):(z?pair(1,flush(m-1,x)):4n*pump(m-1,16n*x+15n))]}
 if(n%6===0&&g===1){let[z,x]=parse(pre(4,t));return[1-z,aug?(z?16n*pair(m-1,x)+15n:pair(m-1,4n*x)):pair(m-1,z?x:4n*x)]}
 if(n%6===2&&g===2&&!aug&&m===0){let[z,x]=parse(t);if(z)return[1,16n*x+15n];throw Error("short2")}
 if(n%6===0&&g===2){
   if((t&31n)===19n){
     let[z,x]=parse(t>>4n);
     if(!z){let[w,b]=parse(x,false);return[w,aug&&!w?16n*pair(m,256n*b+240n)+15n:pair(m,256n*b+(w?204n:240n))]}
   }
   let[z,x]=parse(t,false);
   return[z,aug&&!z?16n*pair(m-1,256n*x+240n)+15n:pair(m-1,256n*x+(z?204n:240n))];
 }
 if(n%6===4&&g===1){
   let[z,x]=parse(t,false);
   if(aug)return[1-z,z?pair(m,256n*x+204n)/4n:pair(m,256n*x+240n)];
   if(m>=1)return[1-z,z?pair(m-1,256n*x+204n):pair(m,256n*x+240n)];
   if(!z)return[1,256n*x+240n];
   throw Error("short4");
 }
 throw Error("unsupported "+aug+" "+n+"/"+g);
}
function step(s){let[z,x]=parse(s);if(z&&x%4n!==0n)throw Error("terminal alignment");return z?pump(1,4n*x+15n):16n*x+15n}
function rle(s){
 const w=s.toString(2),a=[];
 for(let i=w.length-1;i>=0;){
   let n=0,g=0;
   while(i>=0&&w[i]==="1"){n++;i--}
   while(i>=0&&w[i]==="0"){g++;i--}
   a.push([n,i<0?-1:g]);
 }
 return a;
}
function sample(n){
 const out=[];let s=15n;
 for(let i=0;i<n;i++){out.push(rle(s));s=step(s)}
 return out;
}
function tokenizer({nmax=24,nperiod=6,gmax=8,compress=true,smax=0,speriod=1}={}){
 const nclass=n=>n<=nmax?n:nmax+1+(n-nmax-1)%nperiod;
 const gclass=g=>g<0?-1:Math.min(g,gmax+1);
 const sclass=s=>s<=smax?s:smax+1+(s-smax-1)%speriod;
 const token=(n,g)=>nclass(n)+"/"+gclass(g);
 const stable=(n,g)=>n===8&&g===2;
 const stok=c=>"S"+c;
 const tokens=rs=>{
   let a=[],c=0;
   for(const [n,g] of rs){
     if(compress&&stable(n,g)){c=sclass(c+1);continue}
     if(c){a.push(stok(c));c=0}
     a.push(token(n,g));
   }
   if(c)a.push(stok(c));
   return a;
 };
 return {nclass,gclass,sclass,token,stable,stok,tokens,compress};
}
function inferLanguage(samples,opts={},limit=300000){
 const k=opts.k||2,T=tokenizer(opts);
 const hs=[],hm=new Map(),ht=[],ends=new Set();
 const hist=h=>{
   const key=h.join(",");
   if(!hm.has(key)){hm.set(key,hs.length);hs.push(h);ht.push(new Map())}
   return hm.get(key);
 };
 const start=hist(k===1?[]:["^"]);
 function extend(h,t){
   const dest=hist(k===1?[]:[...hs[h],t].slice(-(k-1)));
   ht[h].set(t,dest);return dest;
 }
 for(const rs of samples){
   let h=start;
   for(const t of T.tokens(rs))h=extend(h,t);
   ends.add(h);
 }
 function feed(h,c,n,g){
   if(T.compress&&T.stable(n,g))return [h,T.sclass(c+1)];
   if(c){h=ht[h].get(T.stok(c));if(h===undefined)return null}
   h=ht[h].get(T.token(n,g));
   return h===undefined?null:[h,0];
 }
 const states=[],idx=new Map(),delta=[],accept=[];
 function add(h,c,n,g){
   const key=[h,c,n,g].join("|");
   if(!idx.has(key)){
     if(states.length>=limit)throw Error("candidate DFA state limit "+limit);
     idx.set(key,states.length);states.push([h,c,n,g]);
   }
   return idx.get(key);
 }
 add(start,0,0,0);
 const dead=add(-1,0,0,0);
 for(let i=0;i<states.length;i++){
   const [h,c,n,g]=states[i];
   if(h<0){delta[i]=[dead,dead];accept[i]=false;continue}
   if(n===0){delta[i]=[dead,add(h,c,1,0)];accept[i]=false;continue}
   const z=feed(h,c,n,-1);accept[i]=z!==null&&ends.has(z[0]);
   if(g===0)delta[i]=[add(h,c,n,1),add(h,c,T.nclass(n+1),0)];
   else{
     const v=feed(h,c,n,g);
     delta[i]=[add(h,c,n,T.gclass(g+1)),v?add(v[0],v[1],1,0):dead];
   }
 }
 return {dfa:{start:0,delta,accept},histories:hs.length,tokenizer:T};
}
function liveStates(d){
 const rev=d.delta.map(()=>[]),live=d.accept.slice(),queue=[];
 for(let i=0;i<d.delta.length;i++){for(const v of d.delta[i])rev[v].push(i);if(live[i])queue.push(i)}
 for(let i=0;i<queue.length;i++)for(const v of rev[queue[i]])if(!live[v]){live[v]=true;queue.push(v)}
 return live;
}
// Direct inclusion: L subset preimage_T(L), with input-live pruning.
// Returns shortest counterexample, a checked finite closure, or an
// explicit resource-limit result. Never treats cutoff as success.
function checkClosure(t,d,limit=100000){
 const N=d.delta.length,live=liveStates(d),cache=new Map();
 function outgoing(x){
   if(cache.has(x))return cache.get(x);
   const q=Math.floor(x/N),r=x%N,a=[[],[],[]];
   for(const e of t.g[q]){
     let s=r;for(const c of e.out)s=d.delta[s][+c];
     if(live[s])a[e.c+1].push(e.v*N+s);
   }
   cache.set(x,a);return a;
 }
 function closure(xs){
   const s=new Set(xs),q=[...s];
   for(let i=0;i<q.length;i++)for(const y of outgoing(q[i])[0])if(!s.has(y)){s.add(y);q.push(y)}
   return q.sort((a,b)=>a-b);
 }
 const states=[],idx=new Map(),prev=[];
 function add(q,s,p,c){
   const key=q+"|"+s.join(",");
   if(!idx.has(key)){
     if(states.length>=limit)return -1;
     idx.set(key,states.length);states.push([q,s]);prev.push([p,c]);
   }
   return idx.get(key);
 }
 if(!live[d.start])return {closed:true,states:0,products:0};
 add(d.start,closure([d.start]),-1,-1);
 for(let i=0;i<states.length;i++){
   const [q,s]=states[i];
   if(d.accept[q]&&!s.some(x=>t.a[Math.floor(x/N)]&&d.accept[x%N])){
     let w="",j=i;
     while(prev[j][0]>=0){w=prev[j][1]+w;j=prev[j][0]}
     return {closed:false,counterexample:w,states:states.length,products:cache.size};
   }
   const b=[[],[]];for(const x of s){const a=outgoing(x);b[0].push(...a[1]);b[1].push(...a[2])}
   for(let c=0;c<2;c++){
     const v=d.delta[q][c];if(!live[v])continue;
     if(add(v,closure(b[c]),i,c)<0)return {closed:null,states:states.length,products:cache.size,reason:"limit"};
   }
 }
 return {closed:true,states:states.length,products:cache.size};
}
module.exports={parse,step,rle,sample,tokenizer,inferLanguage,checkClosure};
