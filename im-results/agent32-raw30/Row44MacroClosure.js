// Row44 normalized macro closure, exact prefix rules and finite joint abstraction.
// Run with node Row44MacroClosure.js [cap] [ms]; discovery, not Lean certificate.
const rules=[
[0,"11","",0,"","01",6],[0,"101","",0,"","111",5],[0,"100","0",0,"0111","",9],[0,"100","1",0,"111","0",10],
[0,"0","10",0,"011","",6],[0,"0","11",0,"11","0",7],[0,"0","0",1,"11","",5],
[1,"","10",0,"00","",4],[1,"","11",0,"0","0",5],[1,"","010",0,"110","",5],
[1,"","0110",1,"1110","",4],[1,"","01110",0,"01110","",5],[1,"","01111",0,"1110","0",6],
[1,"","0000",0,"1110","",8],[1,"","00010",1,"11110","",7],[1,"","000110",0,"011110","",8],[1,"","000111",0,"11110","0",9],[1,"","001",2,"","",3]];
function find(LP,RP,cap=50000,useSummary=true,workCap=5000000){
const states=[[{a:[],f:[]}],[{a:[],f:[]}]],ids=[new Map([["|",0]]),new Map([["|",0]])],E=[[new Set([0])],[new Set([0])]],EW=[[[]],[[]]],Q=[new Map(),new Map()],tasks=[],seen=new Set(),pars=[LP,RP];let fail="",work=0,failed=null;
function inc(n,t,m){return n<t+m-1?n+1:t}
function feature(s,f,b){
 if(!f.length)return b?[1,1,1,0,0,1]:[];
 let [bit,len,depth,bad,adj,last]=f;
 const m=s===0?2:3,t=s===0?3:4;
 if(bit===b){len=b?inc(len,t,m):Math.min(3,len+1);if(depth===1)last=len%m;return [bit,len,depth,bad,adj,last]}
 if(s===0){
   if((bit===1&&depth>1&&(len%2))||(bit===0&&len>1))bad=Math.min(2,bad+1);
   return [b,1,Math.min(3,depth+1),bad,0,last]
 }
 // When a right leading zero run is buried, its following one run is now complete.
 if(bit===0){let a=len===1&&adj===1?0:len===1&&adj===2?1:len===1&&adj===0?2:len===2&&adj===1?3:4;
  if(a)bad=bad===0?a:5;
  return [1,1,Math.min(3,depth+1),bad,0,last]
 }
 return [0,1,Math.min(3,depth+1),bad,len%3,last]
}
function push(s,i,b){let {a,f}=states[s][i],par=pars[s],z;if(typeof par==="number"){z=[...a,b].slice(-par);while(z.length&&!z[0])z.shift()}else{let [k,t,m,zt=3]=par;if(!a.length&&!b)z=[];else if(a.length&&a.at(-2)===b){let n=a.at(-1);z=[...a.slice(0,-2),b,b?inc(n,t,m):Math.min(zt,n+1)]}else z=[...a,b,1].slice(-2*k)}
let g=useSummary?feature(s,f,b):[],key=z.join(",")+"|"+g.join(","),j=ids[s].get(key);if(j===undefined){j=states[s].length;states[s].push({a:z,f:g});ids[s].set(key,j);E[s].push(new Set());EW[s].push([])}
let e=2*i+b;if(!E[s][j].has(e)){E[s][j].add(e);for(let f of EW[s][j])tasks.push(()=>f(e))}return j}
function prepend(s,i,w){for(let j=w.length-1;j>=0;j--)i=push(s,i,+w[j]);return i}
function emit(q,x){if(q.val.has(x))return;q.val.add(x);for(let f of q.wait)tasks.push(()=>f(x))}
function sub(q,f){q.wait.push(f);for(let x of q.val)tasks.push(()=>f(x))}
function query(s,i,w){let key=i+":"+w,old=Q[s].get(key);if(old)return old;let q={val:new Set(),wait:[]};Q[s].set(key,q);if(!w){q.val.add(i);return q}let b=+w[0],rest=w.slice(1),f=e=>{if((e&1)===b)sub(query(s,e>>1,rest),x=>emit(q,x))};EW[s][i].push(f);for(let e of E[s][i])tasks.push(()=>f(e));return q}
function add(q,l,r){if(fail)return;let key=q+":"+l+":"+r;if(seen.has(key))return;if(seen.size>=cap){fail="cap";return}seen.add(key);for(let rule of rules){if(rule[0]!==q)continue;let [,lp,rp,d,lo,ro]=rule,ql=query(0,l,lp),qr=query(1,r,rp);let combine=(i,j)=>{if(fail)return;if(d===2){fail="hole";failed={q,l:states[0][l],r:states[1][r],i:states[0][i],j:states[1][j]};return}add(d,prepend(0,i,lo),prepend(1,j,ro))};sub(ql,i=>{for(let j of qr.val)combine(i,j)});sub(qr,j=>{for(let i of ql.val)combine(i,j)})}}
add(0,prepend(0,0,"111"),0);
for(let i=0;i<tasks.length&&!fail;i++){tasks[i]();tasks[i]=null;work++;if(work>workCap){fail="work";break}}
return {LP,RP,useSummary,fail,failed,n:seen.size,states:states.map(x=>x.length),work,cert:!fail?{states,E:E.map(x=>x.map(y=>[...y])),joint:[...seen]}:undefined}}
function search(cap,ms){
let a=Date.now(),out=[];outer:for(let total=2;total<=14;total++)for(let l=1;l<total;l++){let r=total-l;if(r>8||l>8)continue;for(let [lm,rm] of [[2,3],[2,6],[3,3],[6,6],[1,1],[2,2]]){let v=find([l,2,lm],[r,2,rm],cap,true);if(!v.fail)return {found:v,trials:out.length,elapsed:Date.now()-a};out.push({...v,cert:undefined});if(Date.now()-a>ms)break outer}}
return {trials:out.length,elapsed:Date.now()-a,best:out.sort((a,b)=>b.n-a.n).slice(0,8)}}
if(typeof process!=="undefined"){const v=search(+(process.argv[2]||100000),+(process.argv[3]||60000));console.log(JSON.stringify(v))}
