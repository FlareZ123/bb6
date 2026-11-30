/*
 * H011 marker-five restricted return transducer.
 * Nearest-first binary words, with implicit zero padding at EOF.
 * Each rule is a direct prefix-word translation of one of the
 * source-proved D0CapGrammar / D0CapRestart constructors.
 *
 * Two exact restart families are fused into the graph: a first-pass
 * output starting 111100 (plainFour 0 reparse), or a first pass
 * of arbitrary ordinary augmented two-gap carries ending in augFour.
 * Other restarts require optional bounded-depth composition.
 * Failure to accept is inconclusive.
 */
"use strict";
const S="111100", P="001111", F="1111", K="00001111", J="00110011";
const rules=[];
function rule(mode,n,g,pre,rep,post,child,extra={}) {
  rules.push({mode,tail:"1".repeat(n)+"0".repeat(g),pre,rep,post,child,loop:true,virtual:"",drop:"",gen:false,...extra});
}
const C="copy";
rule("AN",4,2,"",S,F,C);
rule("PN",4,2,"",P,"",C);
for(const m of ["AT","PT"]) rule(m,6,3,"",P,P,C);
rule("AT",2,7,"",P,P,C);
rule("PT",8,7,"",P,P+P,C);
rule("AN",2,4,"",S,S,"AN");
rule("AT",2,4,"",P,P,"AT");
rule("PN",8,4,"",P,P+"00","AN");
rule("PT",8,4,"",P,P+P,"AT");
rule("AN",2,2,"",S,F,"AN");
rule("PN",8,2,"00",S,F,"AN");
rule("AT",2,2,"","",F,"AT",{loop:false});
rule("AT",8,2,"00",S,F+F,"AT");
rule("PT",8,2,P,"",F,"AT",{loop:false});
rule("PT",14,2,P+"00",S,F+F,"AT");
rule("PT",2,2,"","",F,"AT",{loop:false});
// Exactly one zero: consume the next 1 and feed it back together
// with the four virtual ones required by zeroOneJump.
rule("AT",6,1,"",P,"00","AN",{tail:"11111101",virtual:"11111"});
rule("AN",6,1,F,P,"","AT",{tail:"11111101",virtual:"11111"});
rule("PT",6,1,"",P,"00","AN",{tail:"11111101",virtual:"11111"});
rule("PN",6,1,"",P,"","AT",{tail:"11111101",virtual:"11111"});
rule("AN",6,2,F,P,K,"PN");
rule("AT",6,2,"",P,J,"PT");
rule("PN",6,2,"",P,K,"PN");
rule("PT",6,2,"",P,J,"PT");
// Certified restricted restart: plainFour 0 on the first-pass output.
rule("AN",6,2,F,P,P+K,"AN",{tail:"111111001100",drop:S});
rule("PN",6,2,"",P,P+K,"AN",{tail:"111111001100",drop:S});
rule("AT",4,1,"",P,K,"PN");
rule("AN",4,1,"","","110011","PT",{loop:false});
rule("AN",10,1,F,P,J,"PT");
rule("PT",10,1,"",P,P+K,"PN");
rule("PN",10,1,"",P,J,"PT");
rule("PT",4,1,"","",K,"PN",{loop:false});
// Fused restart whose first AN pass consists of ordinary two-gap
// augTwoNormal carries ending in augFour. Six input ones emit
// 111100, a 1100 carry emits 1111, and a 111100 resolver emits
// 1111 and switches back to the actual suffix. The second pass is P.
rule("AN",6,2,F,P,P+K,"PN",{tail:"111111001100",gen:true});
rule("PN",6,2,"",P,P+K,"PN",{tail:"111111001100",gen:true});
rule("AT",6,2,"",P,P+J,"PT",{tail:"111111001100",gen:true});
rule("PT",6,2,"",P,P+J,"PT",{tail:"111111001100",gen:true});

function rawGraph(extras=[]){
 const names=["top","AN","AT","PN","PT",C], g=names.map(()=>[]);
 const id=s=>names.indexOf(s);
 const node=s=>{names.push(s);g.push([]);return names.length-1};
 const edge=(u,v,read="",write="",virtual="",drop="",gen=false)=>g[u].push({v,read,write,virtual,drop,gen});
 edge(id("top"),id("AN"),"",F);
 edge(id("top"),id("AT"),"",S+F,"","00");
 for(const [i,r] of rules.entries()){
   const a=node("rule"+i), b=node("call"+i);
   edge(id(r.mode),a,"",r.pre);
   if(r.loop)edge(a,a,"111111",r.rep);
   edge(a,b,r.tail,r.post);
   edge(b,id(r.child),"","",r.virtual,r.drop,r.gen);
 }
 // A composed restart consumes the entire recursive suffix. The final
 // node is distinct from copy: no extra suffix may be read after it.
 const done=node("done");
 for(const {mode,pre,post,child} of extras){
   const a=node("generalRestart:"+mode), b=node("generalCall:"+mode);
   edge(id(mode),a,"",pre);
   edge(a,a,"111111",P);
   edge(a,b,"111111001100",post);
   const nodes=child.states.map((_,j)=>node("composed:"+mode+":"+j));
   edge(b,nodes[0]);
   for(let i=0;i<child.states.length;i++){
     if(child.accept[i])edge(nodes[i],done);
     for(const e of child.edges[i])edge(nodes[i],nodes[e.v],e.read,e.out);
   }
 }
 edge(id(C),id(C),"0","0");
 edge(id(C),id(C),"1","1");
 return {g,names,copy:id(C),done};
}
function eatDrop(out,drop) {
 let k=Math.min(out.length,drop.length);
 if(out.slice(0,k)!==drop.slice(0,k))return null;
 return [out.slice(k),drop.slice(k)];
}
// Macro edge graph. A transition may elect to read implicit zero bits
// only at physical EOF: all future external input reads are disabled.
function transducer(mode="top",extras=[]){
 const raw=rawGraph(extras), states=[], edges=[], accept=[], idx=new Map();
 const add=(q,v,d,e,h)=>{
   const key=[q,v,d,e?1:0,h?1:0].join("|");
   if(!idx.has(key)){idx.set(key,states.length);states.push({q,v,d,e,h});edges.push([])}
   return idx.get(key);
 };
 // Match a required parser input chunk against the generated virtual
 // prefix. An active generator reads 1100 -> 1111, or terminates by
 // reading 111100 -> 1111. At most one partial four-bit batch remains.
 function readChoices(read,virt,h){
   const k=Math.min(read.length,virt.length);
   if(read.slice(0,k)!==virt.slice(0,k))return [];
   read=read.slice(k);virt=virt.slice(k);
   if(!read.length)return [{read:"",virt,h}];
   if(!h)return [{read,virt:"",h:false}];
   const out=[];
   for(const [prefix,emit,active] of [["111111","111100",true],["1100","1111",true],["111100","1111",false]])
     for(const c of readChoices(read,emit,active))
       out.push({read:prefix+c.read,virt:c.virt,h:c.h});
   return out;
 }
 add(raw.names.indexOf(mode),"","",false,false);
 for(let i=0;i<states.length;i++){
   const {q,v,d,e,h}=states[i];
   accept[i]=(q===raw.copy||q===raw.done) && v==="" && !h && /^0*$/.test(d);
   if(q===raw.copy&&e&&!v.length&&!h)continue;
   for(const a of raw.g[q])for(const c of readChoices(a.read,v,h)){
     const read=c.read,virt=c.virt;
     const o=eatDrop(a.write,d);if(!o)continue;
     const [out,dd]=o, v2=a.virtual+virt, d2=a.drop+dd;
     if(a.gen&&(c.h||virt.length))continue;
     const h2=c.h||a.gen;
     // Finite buffers, independent of the number of short carries.
     if(v2.length>5||d2.length>6)throw Error("unbounded buffer "+v2+" "+d2);
     if(e){
       if(!/^0*$/.test(read))continue;
       edges[i].push({v:add(a.v,v2,d2,true,h2),read:"",out});
     }else{
       edges[i].push({v:add(a.v,v2,d2,false,h2),read,out});
       for(let j=0;q!==raw.copy&&j<read.length;j++){
         if(/^0+$/.test(read.slice(j)))edges[i].push({v:add(a.v,v2,d2,true,h2),read:read.slice(0,j),out});
       }
     }
   }
 }
 return {states,edges,accept};
}
// Expand read labels into one-bit transitions. Output can be a string.
function expand(t){
 const g=t.edges.map(()=>[]),a=t.accept.slice();
 for(let i=0;i<t.edges.length;i++)for(const e of t.edges[i]){
   let u=i;
   for(let j=0;j<e.read.length-1;j++){const z=g.length;g.push([]);a.push(false);g[u].push({v:z,c:+e.read[j],out:""});u=z}
   g[u].push({v:e.v,c:e.read.length?+e.read[e.read.length-1]:-1,out:e.out});
 }
 return {g,a};
}
// DFA object {delta:[[q0,q1],...], accept:[bool,...], start:int}.
function run(d,w){let q=d.start;for(const b of w)q=d.delta[q][+b];return q}
function accepts(d,w){return d.accept[run(d,w)]}
function liveStates(d){
 const rev=d.delta.map(()=>[]), live=d.accept.slice(), queue=[];
 for(let q=0;q<d.delta.length;q++){for(const v of d.delta[q])rev[v].push(q);if(live[q])queue.push(q)}
 for(let i=0;i<queue.length;i++)for(const v of rev[queue[i]])if(!live[v]){live[v]=true;queue.push(v)}
 return live;
}
function minimize(d){
 // Moore refinement; state counts in this experiment are modest.
 let cl=d.accept.map(x=>x?1:0), prev=-1;
 while(true){
   const keys=new Map(),ncl=[];
   for(let q=0;q<cl.length;q++){
     const k=[cl[q],cl[d.delta[q][0]],cl[d.delta[q][1]]].join(",");
     if(!keys.has(k))keys.set(k,keys.size);
     ncl[q]=keys.get(k);
   }
   cl=ncl;if(keys.size===prev)break;prev=keys.size;
 }
 const reps=[];for(let q=0;q<cl.length;q++)reps[cl[q]]=q;
 return {start:cl[d.start],delta:reps.map(q=>d.delta[q].map(v=>cl[v])),accept:reps.map(q=>d.accept[q])};
}
function preimage(t,d,limit=20000){
 const N=d.delta.length,live=liveStates(d),cache=new Map();
 function outgoing(x){
   if(cache.has(x))return cache.get(x);
   const q=Math.floor(x/N),r=x%N, a=[[],[],[]];
   for(const e of t.g[q]){
     let s=r;for(const c of e.out)s=d.delta[s][+c];
     if(live[s])a[e.c+1].push(e.v*N+s);
   }
   cache.set(x,a);return a;
 }
 function closure(xs){
   const s=new Set(xs),q=[...s];
   for(let i=0;i<q.length;i++)for(const y of outgoing(q[i])[0])if(!s.has(y)){s.add(y);q.push(y)}
   return q.sort((a,b)=>a-b);
 }
 const states=[], map=new Map(), delta=[],accept=[];
 function add(s){
   const key=s.join(",");
   if(!map.has(key)){if(states.length>=limit)throw Error("preimage subset limit "+limit);map.set(key,states.length);states.push(s)}
   return map.get(key);
 }
 add(closure(live[d.start]?[d.start]:[]));
 for(let i=0;i<states.length;i++){
   const s=states[i],b=[[],[]];
   accept[i]=s.some(x=>t.a[Math.floor(x/N)]&&d.accept[x%N]);
   for(const x of s){const a=outgoing(x);b[0].push(...a[1]);b[1].push(...a[2])}
   delta[i]=b.map(z=>add(closure(z)));
 }
 const md=minimize({delta,accept,start:0});
 return {dfa:md,raw:states.length,products:cache.size};
}
function counterexample(a,b){
 const N=b.delta.length,init=a.start*N+b.start,q=[init],prev=new Map([[init,null]]);
 for(let i=0;i<q.length;i++){
   const x=q[i],u=Math.floor(x/N),v=x%N;
   if(a.accept[u]&&!b.accept[v]){
     let w="",z=x;while(prev.get(z)!==null){const [p,c]=prev.get(z);w=c+w;z=p}return w;
   }
   for(let c=0;c<2;c++){const y=a.delta[u][c]*N+b.delta[v][c];if(!prev.has(y)){prev.set(y,[x,c]);q.push(y)}}
 }
 return null;
}
function intersection(a,b){
 const N=b.delta.length,states=[],map=new Map(),delta=[],accept=[];
 const add=(u,v)=>{const x=u*N+v;if(!map.has(x)){map.set(x,states.length);states.push(x)}return map.get(x)};
 add(a.start,b.start);
 for(let i=0;i<states.length;i++){
   const x=states[i],u=Math.floor(x/N),v=x%N;
   accept[i]=a.accept[u]&&b.accept[v];delta[i]=[0,1].map(c=>add(a.delta[u][c],b.delta[v][c]));
 }
 return minimize({delta,accept,start:0});
}
function val(w){let n=0n;for(let i=w.length-1;i>=0;i--)n=2n*n+BigInt(w[i]);return n}
function word(n){return n===0n?"":n.toString(2).split("").reverse().join("")}
const all={start:0,delta:[[0,0]],accept:[true]};
module.exports={rules,transducer,expand,minimize,preimage,counterexample,intersection,accepts,run,all,val,word};

/* Exhaustive finite certificate of bounded lag and canonical growth. */
function lengthCertificate(t=transducer()){
 const n=t.states.length,rev=Array.from({length:n},()=>[]),live=t.accept.slice(),queue=[];
 for(let i=0;i<n;i++){if(live[i])queue.push(i);for(const e of t.edges[i])rev[e.v].push(i)}
 for(let i=0;i<queue.length;i++)for(const j of rev[queue[i]])if(!live[j]){live[j]=true;queue.push(j)}
 const q=[],seen=new Set(),increments=new Set();let lo=0,hi=0;
 function add(v,d,ib,ob){
   if(!live[v])return;
   if(d< -1||d>18)throw Error("lag violated: "+[v,d,ib,ob]);
   const k=[v,d,ib,ob].join(",");
   if(!seen.has(k)){seen.add(k);q.push([v,d,ib,ob])}
 }
 add(0,0,-1,-1);
 for(let i=0;i<q.length;i++){
   const [v,d,ib,ob]=q[i];lo=Math.min(lo,d);hi=Math.max(hi,d);
   if(t.accept[v]&&ib===1){
     if(ob!==1||d<2)throw Error("canonical growth violated: "+q[i]);
     increments.add(d);
   }
   for(const e of t.edges[v])add(e.v,d+e.out.length-e.read.length,e.read.length?+e.read.at(-1):ib,e.out.length?+e.out.at(-1):ob);
 }
 const delta={AN:-2,AT:-3,PN:-6,PT:-3,copy:0};
 for(const r of rules){
   if(r.loop&&r.rep.length!==6)throw Error("nonzero cycle weight");
   if(r.pre.length+r.post.length-r.tail.length+r.virtual.length-r.drop.length-(r.gen?2:0)+delta[r.child]!==delta[r.mode])throw Error("bad mode potential");
 }
 return {macroStates:n,coaccessible:live.filter(Boolean).length,weightedReachable:q.length,minLag:lo,maxLag:hi,canonicalIncrements:[...increments].sort((a,b)=>a-b)};
}
module.exports.lengthCertificate=lengthCertificate;
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(lengthCertificate(),null,2));
