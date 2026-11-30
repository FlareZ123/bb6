// Uniform phase exclusion across every periodic response to a fixed parent driver.
const {sparseG16}=require('./sparse.js');
function assess({s,x,z,m}){
 if(!s.q.ev.length)return {m,free:true};let Q=z-2n;const S=8n*s.q.len,D=S&-S;
 function step(w,x){for(const e of w.ev){let r=x+e.add+e.k;if(r<0n)throw Error("invalid ordinary digit");x=r%2n?(r+9n)/2n:r/2n+2n;}return x+w.tail}
 let mass=s.q.tail;for(const e of s.q.ev)mass+=e.add+e.k+6n;if(mass!==S)throw Error("period mass");
 for(const e of s.p.ev)Q+=e.add+e.k+6n;Q+=s.p.tail;x=step(s.p,x);let seen=new Set();
 while(!seen.has(x)){seen.add(x);x=step(s.q,x);if(seen.size>1000)throw Error("period")}
 // Q need not include the skipped whole periods: they add zero modulo D.
 let min=D,candidates=[],count=0,i=0;
 for(const e of s.q.ev){Q+=e.add+e.k+6n;let r=x+e.add+e.k;if(r<0n)throw Error("invalid ordinary digit");x=r%2n?(r+9n)/2n:r/2n+2n;let residue=((Q-x)%D+D)%D,dist=residue<D-residue?residue:D-residue;if(dist<min)min=dist;if(dist<=5n){count++;if(candidates.length<3)candidates.push({i,dist,Q,x});}i++}
 return {m,child:m+1,min,D,N:s.q.ev.length,count,examples:candidates};
}
function run(n=35){const rows=[];sparseG16({limit:5000000,onLift:x=>rows.push(assess(x))}).solve(n,()=>{});return {n:rows.length,safe:rows.filter(r=>r.count===0).length,rows}}
if(require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]||35)),(_,v)=>typeof v==="bigint"?v.toString():v,2));
module.exports={assess,run};
