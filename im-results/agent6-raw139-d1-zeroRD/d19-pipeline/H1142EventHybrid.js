/* Exact event-level backward pushdown saturation with adaptive left DFA.
 * Input: h1142-event-caps.json. This is an untrusted discovery tool.
 * Usage: node H1142EventHybrid.js [maxRefinements] [checkpoint.json]
 * A successful abstraction still needs a kernel-checked invariant.
 */
function searchMerged(data, options = {}) {
 const report=options.report??(()=>{}), max=options.max??20, maxNodes=options.maxNodes??150000;
 const labels=[...new Set(data.boundary.flatMap(x=>[x.src,x.dst]))].sort((a,b)=>a-b), long=new Set([2,12,18,29,39,48]);
 const finite=new Map([[3,["11","1001","01","11011","1011"]],[14,[]],[15,["11","1"]],[17,[]],[22,["10",""]],[23,["110","10",""]],[30,["110","10010","010","110110","10110",""]],[41,[]],[44,["1",""]],[49,["1","100","0","1101","101"]]]); for(const x of data.boundary){for(const [i,w] of [[x.src,x.a],[x.dst,x.c]])if(!long.has(i)){if(!finite.has(i))finite.set(i,[]);if(!finite.get(i).includes(w))finite.get(i).push(w);}}
 let words=new Set(options.words??[""]), neq=options.neq??[];
 // Seed the trie from exact event observations, not from guessed patterns.
 if(!options.words){
  let rs=Array.from({length:102},(_,i)=>[...data.boundary.filter(x=>x.src===i),...(i<51?data.interior.map(x=>({...x,src:i,dst:i})):[])]);
  let l="",r=data.seed,id=51;
  for(let n=0;n<(options.train??5000);n++){
   words.add(l);let x=rs[id].find(x=>(x.exact?l===x.a:l.startsWith(x.a))&&r.padEnd(x.b.length,"0").startsWith(x.b));
   if(!x)break;l=x.c+l.slice(x.a.length);r=x.d+r.padEnd(x.b.length,"0").slice(x.b.length);id=x.dst;
  }
  for(let x of data.boundary){words.add(x.a);words.add(x.c)}
 }
 function automaton(){
  let A=[{w:"",tag:"###",ch:[-1,-1]}],nodeOf=new Map([["",0]]);
  function addWord(w){let u=0;for(let j=w.length-1;j>=0;j--){let b=+w[j];if(A[u].ch[b]<0){let v=A.length,s=w.slice(j);A[u].ch[b]=v;A.push({w:s,tag:s.padEnd(3,"#").slice(0,3),ch:[-1,-1]});nodeOf.set(s,v)}u=A[u].ch[b]}return u}
  for(let w of words)addWord(w);let bad=neq.map(([a,b])=>[addWord(a),addWord(b)]);
  let par=A.map((_,i)=>i),sz=A.map(()=>1),edge=A.map(x=>x.ch.slice());
  function find(u){if(u<0)return -1;while(par[u]!==u)u=par[u];return u}
  function merge(a,b){
   let undo=[],todo=[[a,b]],ok=true;
   for(let k=0;k<todo.length;k++){let [u,v]=todo[k].map(find);if(u===v)continue;if(A[u].tag!==A[v].tag){ok=false;break}
    if(sz[u]<sz[v])[u,v]=[v,u];
    undo.push([u,v,sz[u],edge[u].slice()]);par[v]=u;sz[u]+=sz[v];
    for(let z=0;z<2;z++){if(edge[u][z]<0)edge[u][z]=edge[v][z];else if(edge[v][z]>=0)todo.push([edge[u][z],edge[v][z]])}
   }
   if(ok)for(let [u,v] of bad)if(find(u)===find(v)){ok=false;break}
   if(!ok)for(let [u,v,n,e]of undo.reverse()){par[v]=v;sz[u]=n;edge[u]=e}
   return ok
  }
  let red=[0],rounds=0;
  while(true){
   red=[...new Set(red.map(find))];let S=new Set(red),blue=[];
   for(let u of red)for(let v of edge[u])if(v>=0&&!S.has(find(v)))blue.push(find(v));
   if(!blue.length)break;
   let v=blue[0],done=false;for(let u of red)if(A[u].tag===A[v].tag&&merge(u,v)){done=true;break}
   if(!done)red.push(v);if(++rounds>100000)throw Error("merge limit");
  }
  let ids=new Map,order=[],W=[],T=[];function intern(u,w){u=find(u);if(u<0)return -1;if(ids.has(u))return ids.get(u);let i=W.length;ids.set(u,i);order.push(u);W.push(w);T.push([]);return i}
  let start=intern(0,"");for(let i=0;i<order.length;i++)for(let b=0;b<2;b++)T[i].push(intern(edge[order[i]][b],b+W[i]));
  function read(u,w){for(let i=w.length-1;i>=0&&u>=0;i--)u=T[u][+w[i]];return u}
  return {W,T,start,read,trie:A.length}
 }
 function saturate(G){
  let {W,T,start,read}=G, E=[],tries=[],ctrls=new Map,info=[],rules=[],dedup=new Set(),rank=0,edgeCount=0;
  function state(tag){let v=E.length;if(v>=maxNodes)throw Error("node limit");E.push([new Map(),new Map()]);info.push(tag);return v}
  function edge(a,b,t,why){let m=E[a][b];if(m.has(t))return false;m.set(t,{a,b,t,why,rank:rank++});edgeCount++;return true}
  let stop=state({stop:true});edge(stop,0,stop,null);edge(stop,1,stop,null);
  function ctrl(i,u){if(u===-1)return stop;let k=i+"/"+u;if(!ctrls.has(k)){let v=state({i,u});ctrls.set(k,v);tries[v]={id:v,ch:[]}}return ctrls.get(k)}
  function concrete(i,w){return long.has(i)?ctrl(i,read(start,w)):finite.get(i)?.includes(w)?ctrl(i,w):stop}
  function child(t,b){if(!t.ch[b]){let v=state({trie:true});t.ch[b]={id:v,ch:[]};edge(t.id,b,v,null)}return t.ch[b]}
  function addRule(x,u,p,q){if(p===stop)return;let k=[p,x.b,q,x.d].join("|");if(dedup.has(k))return;dedup.add(k);
   let t=tries[p];for(let i=0;i<x.b.length-1;i++)t=child(t,+x.b[i]);
   rules.push({x,u,p,q,a:t.id,z:+x.b.at(-1)})
  }
  for(let i of labels){if(long.has(i)){for(let u=0;u<W.length;u++)ctrl(i,u)}else for(let w of finite.get(i)??[])ctrl(i,w)}
  for(let i of long)for(let x of data.interior)for(let u=0;u<W.length;u++)addRule({...x,src:i,dst:i},u,ctrl(i,read(u,x.a)),ctrl(i,read(u,x.c)));
  for(const [i,ws] of finite)if(i<51)for(const w of ws)for(const x of data.interior)if(w.startsWith(x.a))addRule({...x,src:i,dst:i},start,concrete(i,w),concrete(i,x.c+w.slice(x.a.length)));
  for(let x of data.boundary)addRule(x,start,concrete(x.src,x.a),concrete(x.dst,x.c));
  const guards=new Map();for(let r of rules){if(!guards.has(r.p))guards.set(r.p,new Set());guards.get(r.p).add(r.x.b)}
  for(let p of ctrls.values()){
   let g=[...guards.get(p)??[]];
   function walk(t,w,G){if(G.includes(w))return;for(let b of [0,1]){let z=w+b,gg=G.filter(x=>x.startsWith(z));if(!gg.length)edge(t.id,b,stop,{bad:true});else walk(child(t,b),z,gg)}}
   walk(tries[p],"",g)
  }
  function reach(p,w){let a=new Map([[p,[]]]);for(let b of w){let z=new Map;for(let [v,path]of a)for(let [t,e]of E[v][+b])if(!z.has(t))z.set(t,[...path,e]);a=z;if(!a.size)break}return a}
  let seed=concrete(51,"");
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
  let G=automaton(),A;try{A=saturate(G)}catch(e){return {status:String(e),words:[...words],neq,log}}
  let row={iter,words:words.size,neq:neq.length,trie:G.trie,dfa:G.W.length,nfa:A.E.length,edges:A.edgeCount,rules:A.rules.length,rounds:A.rounds,seedBad:!!A.w};
  if(!A.w){log.push(row);report(row);return {status:"CANDIDATE",words:[...words],neq,log,dfa:G.W,trans:G.T,nfa:A.E.map(e=>e.map(m=>[...m.keys()])),controls:[...A.ctrls]}}
  function bad(p,r){
   if(p===A.stop)return true;let a=new Set([p]);for(let b of r){let z=new Set;for(let u of a)for(let v of A.E[u][+b].keys()){if(v===A.stop)return true;z.add(v)}a=z;if(!a.size)return false}
   let todo=[...a];for(let k=0;k<todo.length;k++){let u=todo[k];if(u===A.stop)return true;for(let v of A.E[u][0].keys())if(!a.has(v)){a.add(v);todo.push(v)}}return false
  }
  function ctl(id,l){let u=long.has(id)?G.read(G.start,l):l;return u===-1?A.stop:A.ctrls.get(id+"/"+u)??A.stop}
  let path=A.w,L="",R=data.seed,id=51,div=null,steps=0;
  // Refine at the actual bad-to-good frontier, not an arbitrary early
  // spurious branch of an accepting path. Batch every bad alternative.
  const realRules=Array.from({length:102},(_,i)=>[...data.boundary.filter(x=>x.src===i),...(i<51?data.interior.map(x=>({...x,src:i,dst:i})):[])]);
  let p0=ctl(id,L);
  for(let n=0;n<(options.frontier??20000);n++){
   let x=realRules[id].find(x=>(x.exact?L===x.a:L.startsWith(x.a))&&R.padEnd(x.b.length,"0").startsWith(x.b));
   if(!x){div={error:"authentic cap missing",id,L,R:R.slice(0,100),steps:n};break}
   let nl=x.c+L.slice(x.a.length),nr=x.d+R.padEnd(x.b.length,"0").slice(x.b.length),q=ctl(x.dst,nl);
   if(long.has(x.dst)&&G.read(G.start,nl)<0){let before=words.size;words.add(nl);div={steps:n,id,x,missingActual:nl,added:words.size-before};break}
   if(!bad(q,nr)){
    let before=neq.length,examples=[];
    for(let z of A.rules){
     if(z.p!==p0||!R.padEnd(z.x.b.length,"0").startsWith(z.x.b))continue;
     let rr=z.x.d+R.padEnd(z.x.b.length,"0").slice(z.x.b.length);
     if(!bad(z.q,rr))continue;
     if(!long.has(id))continue;let alt=z.x.a+G.W[z.u];if(L===alt)continue;
     if(!neq.some(([a,b])=>a===L&&b===alt||a===alt&&b===L)){words.add(L);words.add(alt);neq.push([L,alt]);if(examples.length<3)examples.push(alt)}
    }
    div={steps:n,id,x,actual:L,examples,added:neq.length-before};break
   }
   L=nl;R=nr;id=x.dst;p0=q;
  }
  // If the whole tested authentic prefix remains abstractly bad, use the
  // finite saturation witness to find a valid distinguishing pair.
  if(!div){L="";R=data.seed;id=51;
  while(path.length&&steps<200000){
   let at=path.findIndex(e=>e.why!==null);
   if(at<0){div={error:"no derivation"};break}
   let w=path[at].why;
   if(w.bad){div={error:"real or uncovered event",id,L,R:R.slice(0,100),steps};break}
   let {r,path:out}=w,x=r.x;
   if(x.src!==id||!(x.exact?L===x.a:L.startsWith(x.a))||!R.padEnd(x.b.length,"0").startsWith(x.b)){div={error:"guard mismatch",id,L,R:R.slice(0,100),x,steps};break}
   let tail=L.slice(x.a.length),actual=x.c+tail,actualState=G.read(G.start,actual),chosen=r.q===A.stop?-1:A.info[r.q].u;
   if(actualState<0){let before=words.size;words.add(actual);div={steps,id,x,missingActual:actual,added:words.size-before};break}
   if(long.has(id)&&actualState!==chosen){let alternative=x.a+G.W[r.u],before=neq.length;words.add(L);words.add(alternative);
    if(L===alternative){div={error:"identical alternative",steps,id,x,L};break}
    neq.push([L,alternative]);div={steps,id,x,actual:L,alternative,actualOut:actualState,chosenOut:chosen,added:neq.length-before};break}
   L=actual;R=x.d+R.padEnd(x.b.length,"0").slice(x.b.length);id=x.dst;path=[...out,...path.slice(at+1)];steps++;
  }}
  row.div=div??{error:"witness limit",steps};log.push(row);report(row);
  if(!div||div.error||!div.added)return {status:"blocked",words:[...words],neq,log}
 }
 return {status:"refinement limit",words:[...words],neq,log}
}
if(typeof module!=="undefined"&&require.main===module){
 const fs=require("fs"),path=require("path"),data=JSON.parse(fs.readFileSync(path.join(__dirname,"h1142-event-caps.json"),"utf8"));
 const prev=process.argv[3]?JSON.parse(fs.readFileSync(process.argv[3],"utf8")):null;
 const result=searchMerged(data,{max:+(process.argv[2]??20),words:prev?.words,neq:prev?.neq,report:x=>console.log(JSON.stringify(x))});
 fs.writeFileSync("h1142-event-hybrid-checkpoint.json",JSON.stringify(result));console.log(result.status);
}
