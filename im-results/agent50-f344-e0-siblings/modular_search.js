// Pair-run search over exact unresolved tables, adapted from the independently
// checked OneRA959 witness. Search is untrusted; emit_mask + Lean check all hits.
const fs=require("fs");
function build(capG,capN,mod,capRun=5){let data=[[]],ids=new Map([["",0]]),cache=[];function push(s,b){let i=2*s+b;if(cache[i]!==undefined)return cache[i];let a=data[s],v;if(!a.length)v=b?[1,0]:[];else{let n=a.at(-2),z=a.at(-1),g=a.slice(0,-2);if(!b)v=[...g,n,Math.min(capRun,z+1)];else if(!z)v=[...g,Math.min(capRun,n+1),0];else{if(g.length&&g.at(-3)===n&&g.at(-2)===z){let c=g.at(-1)+1;if(c>=capN+mod)c=capN;g[g.length-1]=c}else{g.push(n,z,1);if(g.length>3*capG)g=g.slice(-3*capG);}v=[...g,1,0];}}let key=v.join(","),id=ids.get(key);if(id===undefined){id=data.length;ids.set(key,id);data.push(v)}cache[i]=id;return id;}return {push,data};}
function sat(code,lp,rp,cap=300000){const tm=code.match(/.../g),edge=[[[0]],[[0]]],wait=[[],[]],seen=new Set(),todo=[];let fail=false,bad=null;
function add(q,b,l,r){if(fail)return;let k=`${q},${b},${l},${r}`;if(seen.has(k))return;let a=tm[2*q+b];if(a==="---"||seen.size>=cap){fail=true;bad={q,b,l,r,reason:a==="---"?"hole":"cap"};return;}seen.add(k);todo.push([q,b,l,r,a]);}
function pop(s,e){let [q,b,l,r,a]=s,w=+a[0],n=a.charCodeAt(2)-65,x=e>>1,v=e&1;if(a[1]==="R")add(n,v,lp.push(l,w),x);else add(n,v,x,rp.push(r,w))}
add(0,0,0,0);for(let i=0;i<todo.length&&!fail;i++){let s=todo[i],[q,b,l,r,a]=s,side=a[1]==="R"?1:0,old=side?l:r,p=side?lp:rp,w=+a[0],dest=p.push(old,w),e=2*old+w;let es=edge[1-side][dest];if(!es)es=edge[1-side][dest]=[];if(!es.includes(e)){es.push(e);for(let s2 of wait[1-side][dest]||[]){pop(s2,e);if(fail)break;}}if(fail)break;let x=side?r:l,ws=wait[side][x];if(!ws)ws=wait[side][x]=[];ws.push(s);for(let e2 of edge[side][x]||[]){pop(s,e2);if(fail)break;}}return {ok:!fail,n:seen.size,l:lp.data.length,r:rp.data.length,bad,edge,rows:todo.map(x=>x.slice(0,4))};}
function check(code,c){const tm=code.match(/.../g),keys=new Set(c.rows.map(x=>x.join(","))),e=c.edge; if(!keys.has("0,0,0,0")||!e[0][0].includes(0)||!e[1][0].includes(0))throw Error("blank");let succ=0;for(let [q,b,l,r] of c.rows){let a=tm[2*q+b];if(!a||a==="---")throw Error("hole");let d=a[1]==="R"?1:0,w=+a[0],n=a.charCodeAt(2)-65,old=d?l:r,pop=d?r:l;let targets=[];for(let j=0;j<e[1-d].length;j++)if(e[1-d][j]?.includes(2*old+w))targets.push(j);if(!targets.length)throw Error("push");let ok=false;for(let t of targets){let good=true;for(let x of e[d][pop]||[]){let z=d?[n,x&1,t,x>>1]:[n,x&1,x>>1,t];if(!keys.has(z.join(","))){good=false;break;}}if(good){ok=true;succ+=(e[d][pop]||[]).length;break;}}if(!ok)throw Error("closure");}return {rows:keys.size,edges:e.map(x=>x.reduce((n,a)=>n+(a?.length||0),0)),succ};}

function modular(g,n,m,rc,rm){
 let data=[[]],ids=new Map([["",0]]),cache=[];
 const inc=(x)=>x+1>=rc+rm?rc:x+1;
 function push(s,b){let i=2*s+b;if(cache[i]!==undefined)return cache[i];let a=data[s],v;
 if(!a.length)v=b?[1,0]:[];else{let o=a.at(-2),z=a.at(-1),gs=a.slice(0,-2);if(!b)v=[...gs,o,inc(z)];else if(!z)v=[...gs,inc(o),0];else{if(gs.length&&gs.at(-3)===o&&gs.at(-2)===z){let c=gs.at(-1)+1;if(c>=n+m)c=n;gs[gs.length-1]=c}else{gs.push(o,z,1);if(gs.length>3*g)gs=gs.slice(-3*g);}v=[...gs,1,0];}}
 let key=v.join(","),id=ids.get(key);if(id===undefined){id=data.length;ids.set(key,id);data.push(v)}cache[i]=id;return id}return {push,data}}
const known={"0RA2602":[[2,2,2,3,4],[2,2,2,3,4]],"0RA12134":[[2,2,2,3,4],[4,2,2,3,4]],"0RA12136":[[2,2,2,3,4],[4,2,2,3,4]],"0RB15656":[[1,2,2,5,3],[1,2,2,5,3]],"0RC8844":[[2,2,2,3,2],[2,2,2,3,2]],"0RC19206":[[3,2,2,8,4],[3,2,2,8,4]]};
const misses=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),out=process.argv[3],move=process.argv[4];fs.mkdirSync(out,{recursive:true});
const solved={};
for(const [id,code] of Object.entries(misses)){
 let pairs=[],k=known[move+id];if(k)pairs.push(k);
 else {
  for(let rc of [3,5,8,12])for(let rm of [2,3,4,5,6])for(let [l,r] of [[1,2],[2,1],[1,3],[3,1],[2,3],[3,2],[4,2],[2,4]])pairs.push([[l,2,2,rc,rm],[r,2,2,rc,rm]]);
  for(let rl of [2,3,5,8])for(let rr of [2,3,5,8])for(let ml of [2,3,4])for(let mr of [2,3,4])for(let [l,r] of [[1,2],[2,1],[2,2],[2,3],[3,2]])pairs.push([[l,2,2,rl,ml],[r,2,2,rr,mr]]);
 }
 let found=false,tries=0;
 for(const [pl,pr] of pairs){let c=sat(code,modular(...pl),modular(...pr),k?80000:50000);tries++;if(!c.ok)continue;
  const stats=check(code,c),rec={table:code,params:[pl,pr],stats,cert:c};fs.writeFileSync(out+"/"+id+".json",JSON.stringify(rec));solved[id]={table:code,params:rec.params,stats};console.log("MOD_HIT",id,code,JSON.stringify(solved[id]));found=true;break;}
 if(!found)console.log("MOD_MISS",id,code,tries);
}
fs.writeFileSync(out+"/summary.json",JSON.stringify(solved,null,2));console.log("MOD_TOTAL",Object.keys(solved).length,Object.keys(misses).length);
