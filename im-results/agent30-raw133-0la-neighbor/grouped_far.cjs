/* Certificate sharing across exact machine literals.
   Discovery and all compression are untrusted; FARReuse.lean checks the
   selected finite choice rows once and the exact literal membership per leaf. */
const key=(q,b,l,r)=>((2*q+b)*65536+l)*65536+r;
const popDirection=m=>m%12>=6?0:1;
function masks(c){
  const seen=new Set(c.seen.map(x=>key(...x))),rows=Array.from({length:12},()=>[]);
  if(!seen.has(0)||c.edges.some(s=>!s[0]?.some(([b,i])=>b===0&&i===0)))throw Error("bad seed");
  for(let[q,b,l,r]of c.seen)rows[2*q+b].push([l,r]);
  return rows.map(row=>{
    if(!row.length)return (1<<25)-1;
    let mask=0;
    for(let m=0;m<24;m++){
      const s=popDirection(m),w=+(m>=12),q=m%6;
      if(row.every(pair=>{
        const j=c.pushes[s][pair[s]][w];
        return c.edges[s][j]?.some(([z,i])=>z===w&&i===pair[s])&&
          c.edges[1-s][pair[1-s]].every(([z,i])=>seen.has(s===0?key(q,z,j,i):key(q,z,i,j)));
      }))mask|=1<<m;
    }
    return mask;
  });
}
function admits(mask,p){return p.every((m,j)=>!!(mask[j]&(1<<(m<0?24:m))))}
function quotient(c,s){
  // Incidence quotient, following Agent4's quotient.py; closure is rechecked.
  const inc=c.edges[s].map(()=>[]);
  for(let[q,b,l,r]of c.seen)inc[s?r:l].push((2*q+b)*65536+(s?l:r));
  const groups=new Map(),phi=[],reps=[];
  for(let row of inc){
    row.sort((a,b)=>a-b);let k=row.join(","),id=groups.get(k);
    if(id===undefined){id=reps.length;groups.set(k,id);reps.push(phi.length)}
    phi.push(id);
  }
  if(reps.length===phi.length)return c;
  const edges=c.edges.slice(),pushes=c.pushes.slice(),es=reps.map(()=>new Set());
  for(let i=0;i<phi.length;i++)for(let[b,j]of c.edges[s][i])es[phi[i]].add(2*phi[j]+b);
  edges[s]=es.map(set=>[...set].sort((a,b)=>a-b).map(k=>[k%2,k>>1]));
  pushes[s]=reps.map(i=>c.pushes[s][i].map(j=>phi[j]));
  const seen=[],set=new Set();
  for(let[q,b,l,r]of c.seen){
    if(s)r=phi[r];else l=phi[l];
    const k=key(q,b,l,r);
    if(!set.has(k)){set.add(k);seen.push([q,b,l,r])}
  }
  return {edges,pushes,seen};
}
function compress(p,c){
  if(!admits(masks(c),p))throw Error("invalid original certificate");
  let n;
  do{
    n=c.edges[0].length+c.edges[1].length;
    c=quotient(quotient(c,0),1);
    if(!admits(masks(c),p))throw Error("invalid incidence quotient");
  }while(c.edges[0].length+c.edges[1].length<n);
  return c;
}
/* Least abstract reachable closure when each read row has finitely many
   allowed ordinary moves.  Choices can vary at every step: this is an
   overapproximation of all fixed tables admitted by the choice rows.
   An undefined row is rejecting whenever it is reached. */
function learnChoices(choices,desc,limit=12000){
  const ds=desc.asym??[desc,desc],tab=ds.map(z=>[z[0]]),ids=ds.map(z=>new Map([[z[2](z[0]),0]])),
    D=[[],[]],edges=[[[[0,0]]],[[[0,0]]]],wait=[[[]],[[]]];
  const todo=[[0,0,0,0]],seen=new Set([0]);let failure=false,capped=false;
  function dfa(d,i,b){
    let j=D[d][i]?.[b];if(j!==undefined)return j;
    const y=ds[d][1](tab[d][i],b),k=ds[d][2](y);j=ids[d].get(k);
    if(j===undefined){j=tab[d].length;tab[d].push(y);ids[d].set(k,j);edges[d].push([]);wait[d].push([])}
    (D[d][i]??=[])[b]=j;return j;
  }
  function add(q,b,l,r){
    if(failure||capped)return;const k=key(q,b,l,r);if(seen.has(k))return;
    seen.add(k);todo.push([q,b,l,r]);
    if(choices[2*q+b].includes(-1))failure=true;
    if(todo.length>=limit)capped=true;
  }
  function pop(m,e,j){const [bit,pre]=e;if(popDirection(m)===0)add(m%6,bit,j,pre);else add(m%6,bit,pre,j)}
  function addEdge(d,x,b,pre){
    const es=edges[d][x];if(es.some(e=>e[0]===b&&e[1]===pre))return;
    const e=[b,pre];es.push(e);
    for(let[m,j]of wait[d][x]){pop(m,e,j);if(failure||capped)return}
  }
  for(let i=0;i<todo.length&&!failure&&!capped;i++){
    const [q,b,l,r]=todo[i],ms=choices[2*q+b],pair=[l,r];
    if(!ms.length||ms.includes(-1)){failure=true;break}
    for(const m of ms){
      const w=+(m>=12),d=popDirection(m),x=pair[d],j=dfa(d,x,w);
      addEdge(d,j,w,x);
      const z=pair[1-d];wait[1-d][z].push([m,j]);
      for(const e of edges[1-d][z]){pop(m,e,j);if(failure||capped)break}
      if(failure||capped)break;
    }
  }
  if(failure||capped)return null;
  return {edges,pushes:tab.map((t,d)=>t.map((_,k)=>[D[d][k]?.[0]??0,D[d][k]?.[1]??0])),seen:todo};
}
function descriptor(d,extra,sp){
  return sp[0]==="asym"?{asym:[descriptor(d,extra,sp[1]),descriptor(d,extra,sp[2])]}:
    sp[0]==="modStack"?extra.modStack(d,...sp.slice(1)):
    sp[0]==="xorRle"?extra.xorRle(d,...sp.slice(1)):
    (d[sp[0]]??extra[sp[0]])(...sp.slice(1));
}
function choiceRows(rows,ids){
  return Array.from({length:12},(_,j)=>[...new Set(ids.map(i=>rows[i].p[j]))].sort((a,b)=>a-b));
}
function select(batch,d,extra,opts={}){
  const rows=batch.map(x=>({...x,p:d.parse(x.t)})),pool=[],byMask=new Map();
  function add(c,must,label){
    let mask=masks(c);
    if(!must.every(i=>admits(mask,rows[i].p)))throw Error("invalid candidate "+label);
    const cover=[];for(let i=0;i<rows.length;i++)if(admits(mask,rows[i].p))cover.push(i);
    const cost=c.seen.length+4*(c.edges[0].length+c.edges[1].length)+40;
    const k=cover.join(","),old=byMask.get(k);
    if(old!==undefined){if(pool[old].cost>cost)pool[old]={c,cover,cost,label};return}
    byMask.set(k,pool.length);pool.push({c,cover,cost,label});
  }
  for(let i=0;i<rows.length;i++){
    const c=rows[i].cert;add(c,[i],"single");
    const q=compress(rows[i].p,c);
    if(q!==c)add(q,[i],"quotient");
  }
  // Single-row unions of distinct literals are tried before set cover.
  // Limit each group to the first three distinct source descriptors.
  if(opts.unions!==false){
    const groups=new Map();
    for(let i=0;i<rows.length;i++)for(let s=0;s<12;s++){
      if(rows[i].p[s]<0)continue;
      const p=rows[i].p.slice();p[s]=-2;const k=p.join(",");
      if(!groups.has(k))groups.set(k,[]);groups.get(k).push(i);
    }
    for(const ids of groups.values()){
      if(ids.length<2)continue;
      const choices=choiceRows(rows,ids),specs=new Map();
      for(const i of ids){const sp=rows[i].spec;specs.set(JSON.stringify(sp),sp)}
      for(const sp of [...specs.values()].slice(0,3)){
        const c=learnChoices(choices,descriptor(d,extra,sp),12000);
        if(c){add(c,ids,"row-union");break}
      }
    }
  }
  const unseen=new Set(rows.map((_,i)=>i)),groups=[];
  while(unseen.size){
    let best=null,score=-1,ids=null;
    for(const c of pool){
      const fresh=c.cover.filter(i=>unseen.has(i)),s=fresh.length/Math.sqrt(c.cost);
      if(s>score){best=c;score=s;ids=fresh}
    }
    if(!best||!ids.length)throw Error("incomplete certificate cover");
    const choices=choiceRows(rows,ids),mask=masks(best.c);
    if(!ids.every(i=>admits(mask,rows[i].p)))throw Error("bad assignment");
    for(const i of ids)unseen.delete(i);
    groups.push({cert:best.c,choices,leaves:ids.map(i=>rows[i]),kind:best.label});
  }
  return groups;
}
const bool=b=>b?"true":"false",arr=xs=>"#["+xs.join(", ")+"]";
function trie(xs){
  if(!xs.length)return ".empty";
  if(xs.length===1&&xs[0]===0)return ".leaf";
  return "(.branch "+trie(xs.filter(x=>x%2===0).map(x=>Math.floor(x/2)))+" "+
    trie(xs.filter(x=>x%2===1).map(x=>Math.floor(x/2)))+")";
}
function certTerm(c){
  const stacks=[0,1].map(d=>"⟨"+arr(c.edges[d].map(es=>"["+es.map(([b,i])=>"("+bool(b)+", "+i+")").join(", ")+"]"))+
    ", "+arr(c.pushes[d].map(([a,b])=>"("+a+", "+b+")"))+"⟩");
  const rows=Array.from({length:12},()=>[]);
  for(let[q,b,l,r]of c.seen)rows[2*q+b].push(r+c.edges[1].length*l);
  return "⟨"+stacks.join(", ")+", "+arr(rows.map(xs=>trie([...new Set(xs)].sort((a,b)=>a-b))))+"⟩";
}
const move=x=>"⟨"+bool(x>=12)+","+bool(x%12>=6)+","+x%6+"⟩";
const opt=x=>x<0?"none":"some (some "+move(x)+")";
function table(p){return "forgetHaltRows (literal ["+p.map(x=>x<0?"none":"some "+move(x)).join(", ")+"])";}
function emitBank(batch,prefix,namespace,d,extra,opts={}){
  const groups=select(batch,d,extra,opts),out={},bankMap=[],summary={original:batch.length,groups:groups.length,
    originalStates:batch.reduce((s,x)=>s+x.cert.seen.length,0),sharedStates:groups.reduce((s,x)=>s+x.cert.seen.length,0),kinds:{}};
  const head="import HardRootChecks\nimport FARReuse\n\nnamespace "+namespace+"\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n";
  let bank=0,body="",states=0,n=0;
  const flush=()=>{if(body){out[prefix+"Far"+String(bank++).padStart(3,"0")+".lean"]=head+body+"end "+namespace+"\n";body="";states=0;n=0}};
  for(let i=0;i<groups.length;i++){
    const g=groups[i],gid=String(i).padStart(4,"0"),size=g.cert.seen.length;
    summary.kinds[g.kind]=(summary.kinds[g.kind]||0)+1;
    if(n>=8||states+size>1200)flush();
    const name=prefix+"Far"+String(bank).padStart(3,"0");
    body+="def sharedCert"+gid+" : BB6.Agent4Automata.Cert := "+certTerm(g.cert)+"\n";
    body+="def sharedChoices"+gid+" : BB6.Agent10FARReuse.Choices := "+arr(g.choices.map(xs=>"["+xs.map(opt).join(", ")+"]"))+"\n";
    body+="theorem sharedChecked"+gid+" : BB6.Agent10FARReuse.choicesOK sharedCert"+gid+" sharedChoices"+gid+" = true := by decide +kernel\n";
    for(const x of g.leaves){
      const id=String(x.i).padStart(4,"0");bankMap[x.i]=name;
      body+="def table"+id+" : PartialMachine := "+table(x.p)+"\n";
      body+="theorem safe"+id+" (m : Machine) (hm : compatible table"+id+" m) : WeightedBound 1000 m :=\n"+
        "  weighted_never 1000 m (BB6.Agent10FARReuse.never_of_choices table"+id+" sharedCert"+gid+" sharedChoices"+gid+" sharedChecked"+gid+" (by decide +kernel) m hm)\n";
    }
    body+="#print axioms sharedChecked"+gid+"\n\n";n++;states+=size;
  }
  flush();return {out,bankMap,summary};
}
module.exports={masks,admits,compress,learnChoices,select,emitBank};
