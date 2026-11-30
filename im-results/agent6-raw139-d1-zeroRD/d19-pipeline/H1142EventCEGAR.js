/* Exact event-level backward pushdown saturation with adaptive left DFA.
 * Input: h1142-event-caps.json. This is an untrusted discovery tool.
 * Usage: node H1142EventCEGAR.js [maxRefinements] [checkpoint.json]
 * A successful abstraction still needs a kernel-checked invariant.
 */
function search(data, options = {}) {
 const report=options.report??(()=>{}), max=options.max??20, maxNodes=options.maxNodes??150000;
 const labels=[...new Set(data.boundary.flatMap(x=>[x.src,x.dst]))].sort((a,b)=>a-b), long=new Set(labels.filter(i=>i<51));
 let P=new Set(options.patterns??["","#"]);
 function add(w){let n=P.size;for(let i=0;i<=w.length;i++)for(let j=i;j<=w.length;j++)P.add(w.slice(i,j));return P.size-n}
 if(!options.patterns){for(let n=0;n<=3;n++)for(let j=0;j<2**n;j++){let w=n?j.toString(2).padStart(n,"0"):"";add(w);add(w+"#")}}
 function automaton(){
  let W=[],ix=new Map,T=[],intern=w=>{if(ix.has(w))return ix.get(w);let u=W.length;W.push(w);ix.set(w,u);T.push([]);return u};
  let start=intern("#");
  for(let i=0;i<W.length;i++)for(let b of ["0","1"]){let w=b+W[i];while(!P.has(w))w=w.slice(0,-1);T[i].push(intern(w))}
  function read(u,w){for(let i=w.length-1;i>=0;i--)u=T[u][+w[i]];return u}
  return {W,ix,T,start,read}
 }
 function saturate(G){
  let {W,T,start,read}=G, E=[],tries=[],ctrls=new Map,info=[],rules=[],dedup=new Set(),rank=0,edgeCount=0;
  function state(tag){let v=E.length;if(v>=maxNodes)throw Error("node limit");E.push([new Map(),new Map()]);info.push(tag);return v}
  function edge(a,b,t,why){let m=E[a][b];if(m.has(t))return false;m.set(t,{a,b,t,why,rank:rank++});edgeCount++;return true}
  let stop=state({stop:true});edge(stop,0,stop,null);edge(stop,1,stop,null);
  function ctrl(i,u){let k=i+"/"+u;if(!ctrls.has(k)){let v=state({i,u});ctrls.set(k,v);tries[v]={id:v,ch:[]}}return ctrls.get(k)}
  function child(t,b){if(!t.ch[b]){let v=state({trie:true});t.ch[b]={id:v,ch:[]};edge(t.id,b,v,null)}return t.ch[b]}
  function addRule(x,u,p,q){let k=[p,x.b,q,x.d].join("|");if(dedup.has(k))return;dedup.add(k);
   let t=tries[p];for(let i=0;i<x.b.length-1;i++)t=child(t,+x.b[i]);
   rules.push({x,u,p,q,a:t.id,z:+x.b.at(-1)})
  }
  for(let i of labels){
   if(i>=51)ctrl(i,start);
   else if(long.has(i)){for(let u=0;u<W.length;u++)ctrl(i,u)}
   else{for(let x of data.boundary)if(x.src===i)ctrl(i,read(start,x.a))}
  }
  for(let i of long)for(let x of data.interior)for(let u=0;u<W.length;u++)addRule({...x,src:i,dst:i},u,ctrl(i,read(u,x.a)),ctrl(i,read(u,x.c)));
  for(let x of data.boundary)addRule(x,start,ctrl(x.src,read(start,x.a)),ctrl(x.dst,read(start,x.c)));
  const guards=new Map();for(let r of rules){if(!guards.has(r.p))guards.set(r.p,new Set());guards.get(r.p).add(r.x.b)}
  for(let p of ctrls.values()){
   let g=[...guards.get(p)??[]];
   function walk(t,w,G){if(G.includes(w))return;for(let b of [0,1]){let z=w+b,gg=G.filter(x=>x.startsWith(z));if(!gg.length)edge(t.id,b,stop,{bad:true});else walk(child(t,b),z,gg)}}
   walk(tries[p],"",g)
  }
  function reach(p,w){let a=new Map([[p,[]]]);for(let b of w){let z=new Map;for(let [v,path]of a)for(let [t,e]of E[v][+b])if(!z.has(t))z.set(t,[...path,e]);a=z;if(!a.size)break}return a}
  let seed=ctrl(51,start);
  function witness(){let a=reach(seed,data.seed),todo=[...a.keys()];for(let i=0;i<todo.length;i++){let v=todo[i];if(v===stop)return a.get(v);for(let [u,e]of E[v][0])if(!a.has(u)){a.set(u,[...a.get(v),e]);todo.push(u)}}return null}
  let group=new Map;for(let r of rules){let k=r.q+"|"+r.x.d;if(!group.has(k))group.set(k,{q:r.q,d:r.x.d,rs:[]});group.get(k).rs.push(r)}
  let w=witness(),rounds=0;while(!w){
   let added=0;for(let {q,d,rs}of group.values()){let out=reach(q,d);for(let r of rs)for(let [t,path]of out)if(edge(r.a,r.z,t,{r,path}))added++}
   rounds++;w=witness();if(!added)break;
   if(edgeCount>(options.maxEdges??2000000)||rounds>200)throw Error("saturation limit")
  }
  return {w,E,info,rules,ctrls,edgeCount,rounds,stop}
 }
 let log=[];
 for(let iter=0;iter<max;iter++){
  let G=automaton(),A;try{A=saturate(G)}catch(e){return {status:String(e),patterns:[...P],log}}
  let row={iter,patterns:P.size,dfa:G.W.length,nfa:A.E.length,edges:A.edgeCount,rules:A.rules.length,rounds:A.rounds,seedBad:!!A.w};
  if(!A.w){log.push(row);report(row);return {status:"CANDIDATE",patterns:[...P],log,dfa:G.W,trans:G.T,nfa:A.E.map(e=>e.map(m=>[...m.keys()])),controls:[...A.ctrls]}}
  let path=A.w,L="",R=data.seed,id=51,div=null,steps=0;
  while(path.length&&steps<200000){
   let at=path.findIndex(e=>e.why!==null);
   if(at<0){div={error:"no derivation"};break}
   let w=path[at].why;
   if(w.bad){div={error:"real or uncovered event",id,L,R:R.slice(0,100),steps};break}
   let {r,path:out}=w,x=r.x;
   if(x.src!==id||!(x.exact?L===x.a:L.startsWith(x.a))||!R.padEnd(x.b.length,"0").startsWith(x.b)){div={error:"guard mismatch",id,L,R:R.slice(0,100),x,steps};break}
   let tail=L.slice(x.a.length),old=G.read(G.start,tail),actual=x.c+tail,actualState=G.read(G.start,actual),chosen=A.info[r.q].u;
   if(actualState!==chosen){let u=G.W[old],v=G.W[r.u];let before=P.size;add(x.a+u);add(x.a+v);div={steps,id,x,source:G.W[G.read(G.start,L)],actualTail:u,chosenTail:v,actualOut:G.W[actualState],chosenOut:G.W[chosen],added:P.size-before};break}
   L=actual;R=x.d+R.padEnd(x.b.length,"0").slice(x.b.length);id=x.dst;path=[...out,...path.slice(at+1)];steps++;
  }
  row.div=div??{error:"witness limit",steps};log.push(row);report(row);
  if(!div||div.error||!div.added)return {status:"blocked",patterns:[...P],log}
 }
 return {status:"refinement limit",patterns:[...P],log}
}
if(typeof module!=="undefined"&&require.main===module){
 const fs=require("fs"),path=require("path"),data=JSON.parse(fs.readFileSync(path.join(__dirname,"h1142-event-caps.json"),"utf8"));
 const prev=process.argv[3]?JSON.parse(fs.readFileSync(process.argv[3],"utf8")):null;
 const result=search(data,{max:+(process.argv[2]??20),patterns:prev?.patterns,report:x=>console.log(JSON.stringify(x))});
 fs.writeFileSync("h1142-event-cegar-checkpoint.json",JSON.stringify(result));
 console.log(result.status);
}
