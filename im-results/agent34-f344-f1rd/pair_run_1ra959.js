// Adapted from Agent32's independently checked pair-run-certificate.js.
// Exact partial machine F1=1RA, leaf 959. Final graph checked independently.
// Run: node pair_run_1ra959.js --json
const code="1RB0RC0LA0LF1LD0RA1LE---1RF0LB1LC1RA";
function build(capG,capN,mod,capRun=5){let data=[[]],ids=new Map([["",0]]),cache=[];function push(s,b){let i=2*s+b;if(cache[i]!==undefined)return cache[i];let a=data[s],v;if(!a.length)v=b?[1,0]:[];else{let n=a.at(-2),z=a.at(-1),g=a.slice(0,-2);if(!b)v=[...g,n,Math.min(capRun,z+1)];else if(!z)v=[...g,Math.min(capRun,n+1),0];else{if(g.length&&g.at(-3)===n&&g.at(-2)===z){let c=g.at(-1)+1;if(c>=capN+mod)c=capN;g[g.length-1]=c}else{g.push(n,z,1);if(g.length>3*capG)g=g.slice(-3*capG);}v=[...g,1,0];}}let key=v.join(","),id=ids.get(key);if(id===undefined){id=data.length;ids.set(key,id);data.push(v)}cache[i]=id;return id;}return {push,data};}
function sat(code,lp,rp,cap=300000){const tm=code.match(/.../g),edge=[[[0]],[[0]]],wait=[[],[]],seen=new Set(),todo=[];let fail=false,bad=null;
function add(q,b,l,r){if(fail)return;let k=`${q},${b},${l},${r}`;if(seen.has(k))return;let a=tm[2*q+b];if(a==="---"||seen.size>=cap){fail=true;bad={q,b,l,r,reason:a==="---"?"hole":"cap"};return;}seen.add(k);todo.push([q,b,l,r,a]);}
function pop(s,e){let [q,b,l,r,a]=s,w=+a[0],n=a.charCodeAt(2)-65,x=e>>1,v=e&1;if(a[1]==="R")add(n,v,lp.push(l,w),x);else add(n,v,x,rp.push(r,w))}
add(0,0,0,0);for(let i=0;i<todo.length&&!fail;i++){let s=todo[i],[q,b,l,r,a]=s,side=a[1]==="R"?1:0,old=side?l:r,p=side?lp:rp,w=+a[0],dest=p.push(old,w),e=2*old+w;let es=edge[1-side][dest];if(!es)es=edge[1-side][dest]=[];if(!es.includes(e)){es.push(e);for(let s2 of wait[1-side][dest]||[]){pop(s2,e);if(fail)break;}}if(fail)break;let x=side?r:l,ws=wait[side][x];if(!ws)ws=wait[side][x]=[];ws.push(s);for(let e2 of edge[side][x]||[]){pop(s,e2);if(fail)break;}}return {ok:!fail,n:seen.size,l:lp.data.length,r:rp.data.length,bad,edge,rows:todo.map(x=>x.slice(0,4))};}
function check(code,c){const tm=code.match(/.../g),keys=new Set(c.rows.map(x=>x.join(","))),e=c.edge; if(!keys.has("0,0,0,0")||!e[0][0].includes(0)||!e[1][0].includes(0))throw Error("blank");let succ=0;for(let [q,b,l,r] of c.rows){let a=tm[2*q+b];if(!a||a==="---")throw Error("hole");let d=a[1]==="R"?1:0,w=+a[0],n=a.charCodeAt(2)-65,old=d?l:r,pop=d?r:l;let targets=[];for(let j=0;j<e[1-d].length;j++)if(e[1-d][j]?.includes(2*old+w))targets.push(j);if(!targets.length)throw Error("push");let ok=false;for(let t of targets){let good=true;for(let x of e[d][pop]||[]){let z=d?[n,x&1,t,x>>1]:[n,x&1,x>>1,t];if(!keys.has(z.join(","))){good=false;break;}}if(good){ok=true;succ+=(e[d][pop]||[]).length;break;}}if(!ok)throw Error("closure");}return {rows:keys.size,edges:e.map(x=>x.reduce((n,a)=>n+(a?.length||0),0)),succ};}
const c=sat(code,build(3,2,2,18),build(2,2,2,18),100000);
if(!c.ok)throw Error(JSON.stringify(c.bad));
const stats=check(code,c);
if(c.n!==12552||c.l!==791||c.r!==235||stats.succ!==13637||stats.edges.join(",")!=="912,252")throw Error("unexpected census");
console.log(JSON.stringify(stats));
if(process.argv.includes("--json"))console.log(JSON.stringify(c));
