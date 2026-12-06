"use strict";
// Exact closure checker for a forbidden-factor language over valid marked words.
function exactFactorVerifier(T,K,F){
  // Aho-Corasick avoidance automaton. All patterns are finite nonempty words.
  const {H,A,E,Z}=T;
  const left=Array.from({length:K},(_,i)=>-i-1),right=Array.from({length:K+1},(_,i)=>i);
  const alphabet=[H,A,E,Z,...left,...right],nodes=[{next:new Map(),fail:0,bad:false}];
  for(const w of F){
    if(!Array.isArray(w)||!w.length||w.some(x=>!alphabet.includes(x)))throw Error("invalid forbidden factor");
    let i=0;
    for(const a of w){
      if(!nodes[i].next.has(a)){nodes[i].next.set(a,nodes.length);nodes.push({next:new Map(),fail:0,bad:false})}
      i=nodes[i].next.get(a);
    }
    nodes[i].bad=true;
  }
  const queue=[];
  for(const [a,i] of nodes[0].next){nodes[i].fail=0;queue.push(i)}
  for(let n=0;n<queue.length;n++){
    const i=queue[n],v=nodes[i];v.bad=v.bad||nodes[v.fail].bad;
    for(const [a,j] of v.next){
      let f=v.fail;while(f&&!nodes[f].next.has(a))f=nodes[f].fail;
      nodes[j].fail=nodes[f].next.get(a)??0;queue.push(j);
    }
  }
  const go=(i,a)=>{
    if(i<0)return -1;
    while(i&&!nodes[i].next.has(a))i=nodes[i].fail;
    i=nodes[i].next.get(a)??0;return nodes[i].bad?-1:i;
  };
  const walk=(i,w)=>{for(const a of w){i=go(i,a);if(i<0)break}return i};
  // Every permitted prefix before a local window is '#' followed by left tokens.
  const pref=new Map(),lq=[];
  const h=go(0,H);if(h>=0){pref.set(h,[H]);lq.push(h)}
  for(let n=0;n<lq.length;n++){
    const i=lq[n];for(const a of left){const j=go(i,a);if(j>=0&&!pref.has(j)){pref.set(j,[...pref.get(i),a]);lq.push(j)}}
  }
  // Reverse graph of right-token transitions, then every permitted suffix
  // consisting of zero or more right tokens and the terminal '$'.
  const rev=Array.from({length:nodes.length},()=>[]),end=new Map(),rq=[];
  for(let i=0;i<nodes.length;i++){
    if(nodes[i].bad)continue;
    if(go(i,Z)>=0){end.set(i,[Z]);rq.push(i)}
    for(const a of right){const j=go(i,a);if(j>=0)rev[j].push([i,a])}
  }
  for(let n=0;n<rq.length;n++){
    const j=rq[n];for(const [i,a] of rev[j])if(!end.has(i)){end.set(i,[a,...end.get(j)]);rq.push(i)}
  }
  // Local q contains exactly one marker. The returned full word is an
  // actual syntax-valid context avoiding all of F, not a local approximation.
  function extend(q){
    const starts=q[0]===H?new Map([[0,[]]]):pref;
    for(const [i,p] of starts){
      const j=walk(i,q);if(j<0)continue;
      if(q[q.length-1]===Z)return {prefix:p,suffix:[],word:[...p,...q]};
      if(end.has(j))return {prefix:p,suffix:end.get(j),word:[...p,...q,...end.get(j)]};
    }
    return null;
  }
  if(walk(0,[H,A,Z])<0)return {ok:false,reason:"seed excluded"};
  for(const p of T.bad){const e=extend(p);if(e)return {ok:false,reason:"bad guard admitted",p,word:e.word}}
  let checked=0;
  for(const p of F)for(const [l,r] of T.rules(K))for(const q of T.predecessors(p,l,r,K)){
    checked++;const e=extend(q);
    if(e)return {ok:false,reason:"concrete closure counterexample",p,l,r,q,word:e.word,checked};
  }
  return {ok:true,checked,automatonStates:nodes.length,patterns:F.length};
}
module.exports=exactFactorVerifier;
if(require.main===module){const T=require("./factor_search.cjs"),fs=require("fs"),d=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));const r=exactFactorVerifier(T,d.K,d.forbidden);console.log(JSON.stringify(r,null,2));process.exit(r.ok?0:1)}
