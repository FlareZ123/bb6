"use strict";
// Multi-birth dyadic derivative cylinders for the G16 carry model.
// No large affine coefficients are constructed: project slopes to odd moduli.
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}

function packModulus(limit){
 let mod=1n;
 for(let d=3;d<=limit;d+=2){const x=BigInt(d);mod=mod/gcd(mod,x)*x;}
 return mod;
}

function* streamGroups(s){
 let a=0n,t=0n;
 for(let pass=0;;pass++){
   const w=pass===0?s.p:s.q;
   if(pass>0&&!w.ev.length)return;
   for(const e of w.ev){yield {a:a+e.add,c:e.k+2n,t:t+e.at+1n};a=0n;}
   a+=w.tail;t+=w.len;
 }
}

function cylinder(s,w,v,horizon,cap,mod){
 const pair=(a,b=0n)=>({a,b});
 const add=(a,b)=>{const c=a+b;return c>=mod?c-mod:c;};
 const half=x=>(x%2n?x+mod:x)/2n;
 let stack=[],h=1,n=0,checks=0;
 const total=(1n<<BigInt(v))%mod;
 for(let j=v-1;j>=0;j--)stack.push(pair(w<<BigInt(j),(1n<<BigInt(j))%mod));
 stack.push(pair((w+5n)/2n,half(1n)),pair((w-1n)/2n,half(1n)));
 const out=[];
 for(const g of streamGroups(s)){
   if(n===cap)return {out,n,checks,cap:true};
   n++;stack[0].a+=g.a;let c=pair(g.c);
   for(let i=0;i<stack.length;i++){
     const x=stack[i],b=add(x.b,c.b);
     if(i===stack.length-1){
       const Q=x.a+c.a+2n;
       out.push({Q,slope:b,E:h+1,n,t:g.t});
       if(out.length===horizon)return {out,n,checks};
       let odd=Q,vv=0;while(odd%2n===0n){odd/=2n;vv++;}
       if(odd===1n)return {out,n,checks,hit:true};
       let b0=b;for(let j=0;j<vv;j++)b0=half(b0);
       stack.pop();let higher=b0,rev=[];
       for(let j=0;j<vv;j++){rev.push(pair(odd<<BigInt(j),higher));higher=add(higher,higher);}
       stack.push(...rev.reverse(),pair((odd+5n)/2n,half(b0)),pair((odd-1n)/2n,half(b0)));
       h+=vv+1;break;
     }
     const r=x.a+c.a-2n;if(r<0n)throw Error("negative carry");
     const b0=half(b);h++;
     if(r%2n){stack[i]=pair((r+9n)/2n,b0);stack[i+1].a+=(r+3n)/2n;stack[i+1].b=add(stack[i+1].b,b0);break;}
     stack[i]=pair(r/2n+2n,b0);c=pair(r/2n,b0);
   }
   if(stack.reduce((a,x)=>add(a,x.b),0n)!==total)throw Error("slope mass conservation");
   checks++;
 }
 return {out,n,checks,trap:true};
}

function powerCertificate(Q,slope,limit,cache){
 const constraints=[];
 for(let d=3;d<=limit;d+=2){
   if(slope%BigInt(d)!==0n)continue;
   let cycle=cache.get(d);
   if(!cycle){
     const table=new Int32Array(d);table.fill(-1);let x=1,p=0;
     do{table[x]=p++;x=2*x%d;}while(x!==1);
     cycle={table,p};cache.set(d,cycle);
   }
   const residue=Number(Q%BigInt(d)),e=cycle.table[residue],p=cycle.p;
   if(e<0)return {kind:"mod",d,residue,p};
   for(const a of constraints){
     const g=Number(gcd(BigInt(p),BigInt(a.p)));
     if(e%g!==a.e%g)return {kind:"crt",left:a,right:{d,residue,e,p},g};
   }
   constraints.push({d,residue,e,p});
 }
 return null;
}

function runExperiment(sparseG16,n=35,horizon=8,cap=300000,limit=4095){
 const mod=packModulus(limit),cache=new Map(),events=[],results=[];
 sparseG16({limit:5000000,onBirth:({i,s,w,v,t})=>{
   const r=cylinder(s,w,v,Math.min(horizon,n-i),cap,mod);
   results.push({i,t,w,v,n:r.n,checks:r.checks,cap:!!r.cap,hit:!!r.hit,trap:!!r.trap,
      out:r.out.map(o=>({Q:o.Q,t:o.t,E:o.E,n:o.n,cert:powerCertificate(o.Q,o.slope,limit,cache)}))});
 }}).solve(n,e=>events.push({t:e.t,Q:e.P+2n,m:e.m,hit:e.hit}));
 let matched=0;
 for(const r of results)for(let j=0;j<r.out.length;j++){
   const e=events[r.i+j];if(!e||e.Q!==r.out[j].Q||e.t-r.t!==r.out[j].t)throw Error("actual disagreement "+r.i+"/"+j);
   matched++;
 }
 const coverage=[];
 for(let k=2;k<=events.length;k++){
   const tests=results.flatMap(r=>r.i<k&&r.i+r.out.length>=k?[{birth:r.i,span:k-r.i,...r.out[k-r.i-1]}]:[]);
   const best=tests.filter(r=>r.cert).sort((a,b)=>a.span-b.span)[0]||null;
   coverage.push({event:k,Q:events[k-1].Q,single:!!tests.find(r=>r.span===1&&r.cert),best});
 }
 return {n,horizon,cap,limit,matched,checks:results.reduce((a,r)=>a+r.checks,0),caps:results.filter(r=>r.cap).map(r=>r.i),single:coverage.filter(r=>r.single).length,excluded:coverage.filter(r=>r.best).length,coverage};
}

if(require.main===module){
 const {sparseG16}=require("./sparse.js");
 const r=runExperiment(sparseG16,...process.argv.slice(2).map(Number));
 console.log(JSON.stringify(r,(_,v)=>typeof v==="bigint"?v.toString():v,2));
}
module.exports={cylinder,powerCertificate,packModulus,runExperiment};
