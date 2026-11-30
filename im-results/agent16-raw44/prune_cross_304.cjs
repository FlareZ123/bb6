// Untrusted regular invariant search. Exact finite preimages prune a
// pumped-prefix/run-token hypothesis, rather than widening raw-bit k-grams.
// Any successful candidate still needs the independent Lean crossing checker.
const P="0111111", H="001110000111", J="0001110111111";
function split(w){let n=0;while(w.startsWith(P)&&w[7]!=="1"){w=w.slice(7);n++}return [n,[...w.matchAll(/0+1+/g)].map(x=>x[0])]}
function accepts(d,w){let q=0;for(const b of w){q=d.rows[q]?.[+b]??-1;if(q<0)return false}return d.acc.has(q)}
function minimal(d,minimize){let [rows,acc]=minimize(d);return {rows,acc:new Set(acc)}}
function makeGrammar(samples,k,M,cap,minimize){
  let ed=[],ep=[],final=new Set();function node(){ed.push([[],[]]);ep.push([]);return ed.length-1}
  let a=node(),p=a;function path(q,w,z){if(!w.length){ep[q].push(z);return}for(let i=0;i<w.length;i++){let t=i+1===w.length?z:node();ed[q][+w[i]].push(t);q=t}}
  for(let i=0;i<M;i++){let t=node();path(p,P,t);p=t}path(p,P,p);let start=node();ep[p].push(start);
  let ctx=new Map([["",start]]),cache=new Set();
  for(let w of samples){let [n,tokens]=split(w);if(n<M)continue;if(tokens.join("")!==w.slice(n*P.length))throw Error("bad tokenization");
    let c=[],q=start;for(let t of tokens){let nc=[...c,t].slice(-k),key=nc.join("|");let r=ctx.get(key);if(r===undefined){r=node();ctx.set(key,r)}let e=q+"|"+t+"|"+r;if(!cache.has(e)){cache.add(e);path(q,t,r)}q=r;c=nc}final.add(q)
  }
  let end=node();ed[end][0].push(end);for(let q of final)ep[q].push(end);
  function closure(S){let A=[...new Set(S)];for(let i=0;i<A.length;i++)for(let x of ep[A[i]])if(!A.includes(x))A.push(x);return A.sort((a,b)=>a-b)}
  let init=closure([0]),ss=[init],ids=new Map([[init.join(","),0]]),rows=[],acc=new Set();
  for(let i=0;i<ss.length;i++){let S=ss[i];if(S.includes(end))acc.add(i);rows.push([0,1].map(b=>{let V=closure(S.flatMap(x=>ed[x][b]));if(!V.length)return -1;let key=V.join(",");if(!ids.has(key)){ids.set(key,ss.length);ss.push(V)}return ids.get(key)}));if(ss.length>cap)throw Error("grammar state cap")}
  return minimal({rows,acc},minimize)
}
function prefixQuotient(d,read,replace){let q=0;for(let b of read){q=d.rows[q]?.[+b]??-1;if(q<0)return {rows:[[-1,-1]],acc:new Set()}}let n=replace.length,rows=Array.from({length:n},()=>[-1,-1]);for(let i=0;i<n;i++)rows[i][+replace[i]]=i===n-1?n+q:i+1;rows.push(...d.rows.map(a=>a.map(x=>x<0?-1:x+n)));return {rows,acc:new Set([...d.acc].map(x=>x+n))}}
function preRestricted(d,g,rel,cap,minimize){
  let n=g.rows.length,H=rel.out.length,rev=Array.from({length:n*H},()=>[]),good=new Set();
  for(let h=0;h<H;h++)for(let q=0;q<n;q++){let p=h*n+q;for(let [x,y,r] of rel.out[h])if(x===0){let t=g.rows[q][y];if(t>=0)rev[r*n+t].push(p)}}
  let todo=[...g.acc];for(let q of todo)good.add(q);for(let i=0;i<todo.length;i++)for(let p of rev[todo[i]])if(!good.has(p)){good.add(p);todo.push(p)}
  let q0=g.rows[0][0];if(q0<0)return {rows:[[-1,-1]],acc:new Set()};
  let init=[0,[n+q0]],sets=[init],map=new Map([["0|"+(n+q0),0]]),rows=[],acc=new Set();
  for(let i=0;i<sets.length;i++){let [u,S]=sets[i];if(d.acc.has(u)&&S.some(x=>good.has(x)))acc.add(i);let ts=[new Set(),new Set()];
    for(let p of S){let h=Math.floor(p/n),q=p%n;for(let [x,y,r] of rel.out[h])if(d.rows[u][x]>=0){let t=g.rows[q][y];if(t>=0)ts[x].add(r*n+t)}}
    rows.push(ts.map((t,x)=>{if(!t.size)return -1;let v=d.rows[u][x],V=[...t].sort((a,b)=>a-b),key=v+"|"+V.join(",");if(!map.has(key)){map.set(key,sets.length);sets.push([v,V])}return map.get(key)}));
    if(sets.length>cap)throw Error("preimage state cap "+sets.length)
  }return minimal({rows,acc},minimize)
}
function search304(setup,N=10000000,k=2,M=3,cap=100000,rounds=30){
  const {collect,relation,minimize,domain,image}=setup(N,null),c=collect(),R=c.edges.map(relation),samples=c.words[2].filter(w=>split(w)[0]>=M);
  let d=makeGrammar(c.words[2],k,M,cap,minimize),report=[];
  for(let i=0;i<rounds;i++){
    let g0=prefixQuotient(d,P+P,H),g1=prefixQuotient(d,P+P,J),ds=[g0,g1,d],pos=samples.filter(w=>accepts(d,w)).length;
    let dom=ds.map((d,j)=>domain(d,R[j],cap)),im=ds.map((d,j)=>image(d,ds[(j+1)%3],R[j],cap));
    report.push({i,size:d.rows.length,pos,total:samples.length,dom:dom.map(x=>x.err===undefined?x.count:x.err.slice(0,100)),image:im.map(x=>x.err===undefined?x.count:typeof x.err==="string"?x.err:x.err.w.slice(0,100))});
    if(dom.every(x=>x.err===undefined)&&im.every(x=>x.err===undefined)&&pos>0)return {report,certificate:{id:304,period:3,table:"1RB1RF_1RC0LB_0RD0RE_1LD1LB_---1RF_0RC1RA",languages:ds.map(d=>[d.rows,[...d.acc]]),edges:c.edges.map(e=>[...e.values()]),sample:samples.find(w=>accepts(d,w))}};
    if(!pos)break;
    try{d=preRestricted(d,g0,R[2],cap,minimize)}catch(e){report.push({i,error:String(e)});break}
  }return {report}
}
if(require.main===module){let r=search304(require("./learn_cross_304.cjs").solve304,...process.argv.slice(2).map(Number));console.log(JSON.stringify(r.report));if(r.certificate)require("fs").writeFileSync("cross304-pruned.json",JSON.stringify(r.certificate))}
module.exports={search304};
