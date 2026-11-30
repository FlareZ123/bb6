/* Exact finite transducer composition for nested H011 restarts.
 * All graphs are relations on finite least-significant-first words
 * interpreted with infinite zero padding. Composition matches the
 * first output word literally to the second input word.
 */
function trim(t){
 const n=t.edges.length,rev=Array.from({length:n},()=>[]),live=t.accept.slice(),q=[];
 for(let i=0;i<n;i++){if(live[i])q.push(i);for(const e of t.edges[i])rev[e.v].push(i)}
 for(let i=0;i<q.length;i++)for(const v of rev[q[i]])if(!live[v]){live[v]=true;q.push(v)}
 const ids=new Map(),states=[],edges=[],accept=[],qs=[];
 const add=u=>{if(!ids.has(u)){ids.set(u,states.length);states.push(t.states[u]);edges.push([]);accept.push(t.accept[u]);qs.push(u)}return ids.get(u)};
 if(!live[0])return {states:[null],edges:[[]],accept:[false]};
 add(0);for(let i=0;i<qs.length;i++)for(const e of t.edges[qs[i]])if(live[e.v])edges[i].push({...e,v:add(e.v)});
 return {states,edges,accept};
}
function micro(t){
 t=trim(t);const states=t.states.slice(),edges=t.edges.map(()=>[]),accept=t.accept.slice();
 function node(){states.push(null);edges.push([]);accept.push(false);return states.length-1}
 for(let i=0;i<t.edges.length;i++)for(const e of t.edges[i]){
   const steps=[...e.read].map(r=>[r,""]).concat([...e.out].map(o=>["",o]));
   if(!steps.length)steps.push(["",""]);let u=i;
   for(let j=0;j<steps.length;j++){const v=j===steps.length-1?e.v:node(),[read,out]=steps[j];edges[u].push({v,read,out});u=v}
 }
 return {states,edges,accept};
}
// Product construction with epsilon transitions. A first-only edge
// emits no intermediate symbol, a second-only edge reads no intermediate
// symbol, and a paired edge matches exactly one intermediate bit.
function compose(first,second,limit=400000){
 const a=micro(first),b=micro(second),N=b.states.length,states=[],edges=[],accept=[],ids=new Map();
 // Between paired symbols first-only edges can be moved before all
 // second-only edges: their component states are independent.
 const add=(p,q,phase)=>{const k=2*(p*N+q)+phase;if(!ids.has(k)){if(states.length>=limit)throw Error("composition limit "+limit);ids.set(k,states.length);states.push([p,q,phase]);edges.push([]);accept.push(a.accept[p]&&b.accept[q])}return ids.get(k)};
 add(0,0,0);
 for(let i=0;i<states.length;i++){
   const [p,q,phase]=states[i];
   for(const x of a.edges[p]){
     if(!x.out){if(phase===0)edges[i].push({v:add(x.v,q,0),read:x.read,out:""});}
     else for(const y of b.edges[q])if(x.out===y.read)edges[i].push({v:add(x.v,y.v,0),read:x.read,out:y.out});
   }
   for(const y of b.edges[q])if(!y.read)edges[i].push({v:add(p,y.v,1),read:"",out:y.out});
 }
 return trim({states,edges,accept});
}
// A compressed graph may safely contract nonaccepting vertices with
// exactly one outgoing edge (apart from self loops). This preserves the
// relation, not merely its accepted input language.
function contract(t,maxChunk=48){
 t=trim(t);
 const incoming=Array.from({length:t.states.length},()=>0);
 for(const es of t.edges)for(const e of es)incoming[e.v]++;
 const keep=t.states.map((_,i)=>i===0||t.accept[i]||incoming[i]!==1||t.edges[i].length!==1||t.edges[i][0].v===i);
 const ids=new Map(),states=[],edges=[],accept=[];
 const add=u=>{if(!ids.has(u)){ids.set(u,states.length);states.push(u);edges.push([]);accept.push(t.accept[u])}return ids.get(u)};
 add(0);
 for(let i=0;i<states.length;i++)for(const e of t.edges[states[i]]){
   let {v,read,out}=e;
   while(!keep[v]&&read.length+out.length<maxChunk){const f=t.edges[v][0];read+=f.read;out+=f.out;v=f.v}
   edges[i].push({v:add(v),read,out});
 }
 return {states,edges,accept};
}
function restartExtras(A,previous=[],limit=400000){
 const an=A.transducer("AN",previous),pn=A.transducer("PN",previous),pt=A.transducer("PT",previous);
 const n=contract(compose(an,pn,limit)),t=contract(compose(an,pt,limit));
 return [
   {mode:"AN",pre:"1111",post:"00111100001111",child:n},
   {mode:"PN",pre:"",post:"00111100001111",child:n},
   {mode:"AT",pre:"",post:"00111100110011",child:t},
   {mode:"PT",pre:"",post:"00111100110011",child:t}
 ];
}
function depthGraph(A,depth=1,limit=400000){
 let ex=[];
 for(let i=0;i<depth;i++)ex=restartExtras(A,ex,limit);
 return trim(A.transducer("top",ex));
}
module.exports={trim,micro,compose,contract,restartExtras,depthGraph};
