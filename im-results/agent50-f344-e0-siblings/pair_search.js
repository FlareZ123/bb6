// Pair-run search over exact unresolved tables, adapted from the independently
// checked OneRA959 witness. Search is untrusted; emit_mask + Lean check all hits.
const fs=require("fs");
function build(capG,capN,mod,capRun=5){let data=[[]],ids=new Map([["",0]]),cache=[];function push(s,b){let i=2*s+b;if(cache[i]!==undefined)return cache[i];let a=data[s],v;if(!a.length)v=b?[1,0]:[];else{let n=a.at(-2),z=a.at(-1),g=a.slice(0,-2);if(!b)v=[...g,n,Math.min(capRun,z+1)];else if(!z)v=[...g,Math.min(capRun,n+1),0];else{if(g.length&&g.at(-3)===n&&g.at(-2)===z){let c=g.at(-1)+1;if(c>=capN+mod)c=capN;g[g.length-1]=c}else{g.push(n,z,1);if(g.length>3*capG)g=g.slice(-3*capG);}v=[...g,1,0];}}let key=v.join(","),id=ids.get(key);if(id===undefined){id=data.length;ids.set(key,id);data.push(v)}cache[i]=id;return id;}return {push,data};}
function sat(code,lp,rp,cap=300000){const tm=code.match(/.../g),edge=[[[0]],[[0]]],wait=[[],[]],seen=new Set(),todo=[];let fail=false,bad=null;
function add(q,b,l,r){if(fail)return;let k=`${q},${b},${l},${r}`;if(seen.has(k))return;let a=tm[2*q+b];if(a==="---"||seen.size>=cap){fail=true;bad={q,b,l,r,reason:a==="---"?"hole":"cap"};return;}seen.add(k);todo.push([q,b,l,r,a]);}
function pop(s,e){let [q,b,l,r,a]=s,w=+a[0],n=a.charCodeAt(2)-65,x=e>>1,v=e&1;if(a[1]==="R")add(n,v,lp.push(l,w),x);else add(n,v,x,rp.push(r,w))}
add(0,0,0,0);for(let i=0;i<todo.length&&!fail;i++){let s=todo[i],[q,b,l,r,a]=s,side=a[1]==="R"?1:0,old=side?l:r,p=side?lp:rp,w=+a[0],dest=p.push(old,w),e=2*old+w;let es=edge[1-side][dest];if(!es)es=edge[1-side][dest]=[];if(!es.includes(e)){es.push(e);for(let s2 of wait[1-side][dest]||[]){pop(s2,e);if(fail)break;}}if(fail)break;let x=side?r:l,ws=wait[side][x];if(!ws)ws=wait[side][x]=[];ws.push(s);for(let e2 of edge[side][x]||[]){pop(s,e2);if(fail)break;}}return {ok:!fail,n:seen.size,l:lp.data.length,r:rp.data.length,bad,edge,rows:todo.map(x=>x.slice(0,4))};}
function check(code,c){const tm=code.match(/.../g),keys=new Set(c.rows.map(x=>x.join(","))),e=c.edge; if(!keys.has("0,0,0,0")||!e[0][0].includes(0)||!e[1][0].includes(0))throw Error("blank");let succ=0;for(let [q,b,l,r] of c.rows){let a=tm[2*q+b];if(!a||a==="---")throw Error("hole");let d=a[1]==="R"?1:0,w=+a[0],n=a.charCodeAt(2)-65,old=d?l:r,pop=d?r:l;let targets=[];for(let j=0;j<e[1-d].length;j++)if(e[1-d][j]?.includes(2*old+w))targets.push(j);if(!targets.length)throw Error("push");let ok=false;for(let t of targets){let good=true;for(let x of e[d][pop]||[]){let z=d?[n,x&1,t,x>>1]:[n,x&1,x>>1,t];if(!keys.has(z.join(","))){good=false;break;}}if(good){ok=true;succ+=(e[d][pop]||[]).length;break;}}if(!ok)throw Error("closure");}return {rows:keys.size,edges:e.map(x=>x.reduce((n,a)=>n+(a?.length||0),0)),succ};}

const misses=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const out=process.argv[3];fs.mkdirSync(out,{recursive:true});
const grid=[];
for(const run of [5,8,12,18,24])for(const [l,r] of [[1,1],[2,2],[2,1],[1,2],[3,2],[2,3],[3,3]])for(const m of [1,2,3])grid.push([l,r,2,m,run]);
// Prefer smaller grammar sizes and short run caps.
grid.sort((a,b)=>(a[0]+a[1])*a[4]*a[3]-(b[0]+b[1])*b[4]*b[3]);
const solved={};
for(const [id,code] of Object.entries(misses)){
  let found=false,tries=0;
  for(const [l,r,n,m,run] of grid){
    const c=sat(code,build(l,n,m,run),build(r,n,m,run),40000);tries++;
    if(!c.ok)continue;
    const stats=check(code,c),rec={table:code,params:[l,r,n,m,run],stats,cert:c};
    fs.writeFileSync(out+"/"+id+".json",JSON.stringify(rec));
    solved[id]={table:code,params:rec.params,stats};console.log("PAIR_HIT",id,code,JSON.stringify(solved[id]));found=true;break;
  }
  if(!found)console.log("PAIR_MISS",id,code,tries);
}
fs.writeFileSync(out+"/summary.json",JSON.stringify(solved,null,2));
console.log("PAIR_TOTAL",Object.keys(solved).length,Object.keys(misses).length);
