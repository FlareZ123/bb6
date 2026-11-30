// Experimental forward regular model checking of H011.
function live(d){
 const rev=d.delta.map(()=>[]),ok=d.accept.slice(),q=[];
 for(let i=0;i<d.delta.length;i++){if(ok[i])q.push(i);for(const v of d.delta[i])rev[v].push(i)}
 for(let i=0;i<q.length;i++)for(const v of rev[q[i]])if(!ok[v]){ok[v]=true;q.push(v)}
 return ok;
}
function determinize(g,acc,starts,minimize,limit=100000){
 function closure(xs){const s=new Set(xs),q=[...s];for(let i=0;i<q.length;i++)for(const y of g[q[i]][0])if(!s.has(y)){s.add(y);q.push(y)}return q.sort((a,b)=>a-b)}
 const ss=[],map=new Map(),delta=[],accept=[];
 function add(xs){const k=xs.join(",");if(!map.has(k)){if(ss.length>=limit)throw Error("determinization limit "+limit);map.set(k,ss.length);ss.push(xs)}return map.get(k)}
 add(closure(starts));
 for(let i=0;i<ss.length;i++){
   const s=ss[i],b=[[],[]];accept[i]=s.some(x=>acc[x]);
   for(const v of s){b[0].push(...g[v][1]);b[1].push(...g[v][2])}
   delta[i]=b.map(x=>add(closure(x)));
 }
 return minimize({start:0,delta,accept});
}
function forward(t,d,A,limit=100000){
 const ok=live(d),n=d.delta.length;
 const st=[],id=new Map(),g=[],acc=[],queue=[];
 const alloc=()=>{g.push([[],[],[]]);acc.push(false);return g.length-1};
 function node(q,r){
   const key=q*n+r;if(!id.has(key)){id.set(key,alloc());queue.push([q,r]);}
   return id.get(key)
 }
 function link(u,v,w){if(!w.length){g[u][0].push(v);return}
   for(let j=0;j<w.length;j++){const a=j===w.length-1?v:alloc();g[u][1+ +w[j]].push(a);u=a}
 }
 const start=node(0,d.start);
 for(let i=0;i<queue.length;i++){
   const [q,r]=queue[i],u=node(q,r);
   acc[u]=t.accept[q]&&d.accept[r];
   for(const e of t.edges[q]){const r2=A.run({...d,start:r},e.read);if(ok[r2])link(u,node(e.v,r2),e.out)}
 }
 // Remove states not on a path to acceptance.
 const rev=g.map(()=>[]),good=acc.slice(),qs=[];
 for(let i=0;i<g.length;i++){if(good[i])qs.push(i);for(const row of g[i])for(const v of row)rev[v].push(i)}
 for(let i=0;i<qs.length;i++)for(const v of rev[qs[i]])if(!good[v]){good[v]=true;qs.push(v)}
 for(let i=0;i<g.length;i++)g[i]=g[i].map(row=>row.filter(v=>good[v]));
 return determinize(g,acc,good[start]?[start]:[],A.minimize,limit);
}
function union(a,b,A,limit=100000){
 const N=b.delta.length,ss=[],ids=new Map(),delta=[],accept=[];
 function add(u,v){const k=u*N+v;if(!ids.has(k)){if(ss.length>=limit)throw Error("union limit");ids.set(k,ss.length);ss.push([u,v])}return ids.get(k)}
 add(a.start,b.start);
 for(let i=0;i<ss.length;i++){const[u,v]=ss[i];accept[i]=a.accept[u]||b.accept[v];delta[i]=[0,1].map(c=>add(a.delta[u][c],b.delta[v][c]))}
 return A.minimize({start:0,delta,accept});
}
function finite(words,A){
 const delta=[[-1,-1]],accept=[false];
 for(const w of words){let q=0;for(const b of w){let c=+b;if(delta[q][c]<0){delta[q][c]=delta.length;delta.push([-1,-1]);accept.push(false)}q=delta[q][c]}accept[q]=true}
 const dead=delta.length;delta.push([dead,dead]);accept.push(false);
 for(let i=0;i<dead;i++)for(let c=0;c<2;c++)if(delta[i][c]<0)delta[i][c]=dead;
 return A.minimize({start:0,delta,accept});
}
function widen(d,A,k=4,back=true,limit=100000){
 const ok=live(d),n=d.delta.length,rev=Array.from({length:n},()=>[[],[]]);
 for(let i=0;i<n;i++)if(ok[i])for(let c=0;c<2;c++)rev[d.delta[i][c]][c].push(i);
 let cls=Array.from({length:n},(_,i)=>!ok[i]?0:i===d.start?1:d.accept[i]?2:3);
 let count=4;
 for(let step=0;step<k;step++){
   let m=new Map(),next=[];
   for(let i=0;i<n;i++){
     const c=cls[i],key=[c,...d.delta[i].map(v=>cls[v])];
     if(back)for(let b=0;b<2;b++)key.push([...new Set(rev[i][b].map(v=>cls[v]))].sort((a,b)=>a-b).join(","));
     const s=key.join("|");if(!m.has(s))m.set(s,m.size);next.push(m.get(s));
   }
   cls=next;count=m.size;
 }
 const g=Array.from({length:count},()=>[[],[],[]]),acc=Array(count).fill(false);
 for(let i=0;i<n;i++)if(ok[i]){
   const c=cls[i];if(d.accept[i])acc[c]=true;
   for(let b=0;b<2;b++)if(ok[d.delta[i][b]])g[c][b+1].push(cls[d.delta[i][b]]);
 }
 for(const row of g)for(let b=1;b<3;b++)row[b]=[...new Set(row[b])];
 return determinize(g,acc,[cls[d.start]],A.minimize,limit)
}
module.exports={forward,union,finite,widen,determinize};