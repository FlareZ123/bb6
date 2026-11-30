"use strict";
// Exact power-of-two sieve for an absorbing (nonexpanding) top driven
// by an authentic eventually periodic lower stream. See InverseAndMassSieve.md.
const {sparseG16}=require("./sparse.js");
function v2(x){if(x<=0n)throw Error("nonpositive valuation");let k=0;while(!(x&1n)){x>>=1n;k++;}return k;}
function isPower(x){return x>0n&&(x&(x-1n))===0n;}
function mass(w){return w.ev.reduce((z,e)=>z+e.add+e.k+6n,w.tail);}
function factorPeriod(M){
 if(M<=0n)throw Error("nonpositive period mass");
 const a=v2(M);let b=0,z=M>>BigInt(a);
 while(z%5n===0n){z/=5n;b++;}
 if(z!==1n)throw Error("period mass is not 2^a 5^b");
 return {a,b};
}
// Exact existence of k,n>=0 with q+n*M=2^k for M=2^a*5^b.
function phase(q,a,b){
 const v=v2(q);
 if(v<a)return {low:isPower(q),high:false,blocked5:false,v};
 if(b!==0&&q%5n===0n)return {low:false,high:false,blocked5:true,v};
 return {low:false,high:true,blocked5:false,v};
}
function scan(s,x,t,m){
 let F=x-2n,transientHits=0,firstQ=null;
 for(const e of s.p.ev){F+=e.add+e.k+6n;if(firstQ===null)firstQ=F;if(isPower(F))transientHits++;}
 F+=s.p.tail;
 if(!s.q.ev.length)return {m,t:String(t),silent:true,transientCarries:s.p.ev.length,transientHits,firstQ:firstQ===null?null:String(firstQ)};
 const M=mass(s.q),{a,b}=factorPeriod(M);
 if(M!==8n*s.q.len)throw Error("period mass is not 8*length");
 let low=0,high=0,high5=0,maxVal=0,firstHigh=null,firstLow=null;
 const start=F;
 for(const e of s.q.ev){
   F+=e.add+e.k+6n;
   if(firstQ===null)firstQ=F;
   const z=phase(F,a,b);
   maxVal=Math.max(maxVal,z.v);
   if(z.high){high++;if(firstHigh===null)firstHigh=F;}
   if(z.low){low++;if(firstLow===null)firstLow=F;}
   if(z.blocked5)high5++;
 }
 if(F+s.q.tail!==start+M)throw Error("period accumulation mismatch");
 return {m,t:String(t),period:String(s.q.len),a,b,carries:s.q.ev.length,
   transientCarries:s.p.ev.length,transientHits,low,high,high5,maxVal,
   firstQ:firstQ===null?null:String(firstQ),firstHigh:firstHigh===null?null:String(firstHigh),
   firstLow:firstLow===null?null:String(firstLow)};
}
function solve(n,limit){
 const rows=[];
 sparseG16({limit}).solve(n,r=>{
   const row=rows[rows.length-1];
   if(row.firstQ!==null&&BigInt(row.firstQ)!==r.P+2n)throw Error("first carry mismatch");
 },(i,s,x,t,m)=>{rows.push(scan(s,x,t,m));return false;});
 return rows;
}
function test(){
 let cases=0;
 for(let a=0;a<=6;a++)for(let b=0;b<=3;b++){
   const M=2n**BigInt(a)*5n**BigInt(b),order=b===0?1:4*5**(b-1);
   for(let q=1n;q<=2n*M;q++){
     const z=phase(q,a,b);let actual=false;
     const maxK=Math.max(a,q.toString(2).length)+order+1;
     for(let k=0;k<=maxK;k++){
       const p=1n<<BigInt(k);
       if(p>=q&&(p-q)%M===0n){actual=true;break;}
     }
     if(actual!==(z.low||z.high))throw Error("phase mismatch "+q+"/"+M);
     cases++;
   }
 }
 return cases;
}
if(require.main===module){
 console.error("phase tests",test());
 console.log(JSON.stringify(solve(Number(process.argv[2]||34),Number(process.env.G16_EVENT_LIMIT||5000000)),null,2));
}
module.exports={phase,scan,solve,test};
