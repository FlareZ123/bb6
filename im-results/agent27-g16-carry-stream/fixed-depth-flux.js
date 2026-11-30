// Fixed-depth obstruction: inspect all hypothetical future gates at a frozen top.
const {sparseG16}=require('./sparse.js');
const power=x=>x>0n&&(x&(x-1n))===0n;
function analyze(s,x){
 let Q=x-2n,preHits=[],perHits=[],divD=[],i=0;
 for(const e of s.p.ev){Q+=e.add+e.k+6n;if(power(Q))preHits.push({i,Q});i++}
 Q+=s.p.tail;
 if(!s.q.ev.length)return {preHits,perHits,divD,finite:true,empty:!preHits.length};
 let S=s.q.tail;for(const e of s.q.ev)S+=e.add+e.k+6n;
 if(S!==8n*s.q.len)throw Error("flux");
 let D=S&-S,F=S/D,ff=F;while(ff%5n===0n)ff/=5n;if(ff!==1n)throw Error("period factors");
 let j=0,firstQ=null,lastQ=null,min=null;
 for(const e of s.q.ev){
   Q+=e.add+e.k+6n;firstQ??=Q;lastQ=Q;
   if(power(Q))perHits.push({i,Q});
   if(Q<=0n)throw Error("nonpositive gate");
   const rem=Q%D,dist=rem<D-rem?rem:D-rem;
   if(min===null||dist<min)min=dist;
   if(rem===0n)divD.push({j,Q});i++;j++;
 }
 const high=divD.filter(({Q})=>F===1n||Q%5n!==0n);
 return {preHits,perHits,D,S,F,firstQ,lastQ,min,divCount:divD.length,highCount:high.length,divD,empty:!preHits.length&&!perHits.length&&!high.length};
}
function run(n=35){
 const rows=[];
 sparseG16({limit:5000000}).solve(n,()=>{},(i,s,x,t,depth)=>{rows.push({i,depth,t,x,p:s.p.ev.length,N:s.q.ev.length,len:s.q.len,...analyze(s,x)});return false;});
 return {n:rows.length,empty:rows.filter(r=>r.empty).length,rows};
}
if(require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]||35)),(_,v)=>typeof v==="bigint"?v.toString():v,2));
module.exports={analyze,run};
