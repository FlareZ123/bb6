"use strict";
// Untrusted generator for ordinary-kernel, compositional G16 certificates.
// No native_decide or trusted arithmetic oracle is used in generated Lean.
const fs=require("node:fs"),path=require("node:path");
const outdir=process.argv[2]||".",D=Number(process.argv[3]||60),
  CHUNK=Number(process.argv[4]||128),CAP=Number(process.argv[5]||2000000);
if(!Number.isInteger(D)||D<1||D>150||!Number.isInteger(CHUNK)||CHUNK<8||CHUNK>1024||
   !Number.isInteger(CAP)||CAP<100)throw Error("arguments");
fs.mkdirSync(outdir,{recursive:true});
let lines=[],wid=0,tid=0,eid=0,sid=0;
const defs=[],proofs=[];
const push=(...s)=>lines.push(...s);
const pad=i=>String(i).padStart(3,"0");
const wordMod=i=>"G16MassCompWord"+pad(i);
const layerMod=i=>"G16MassCompLayer"+pad(i);
const fmt=us=>"["+us.join(",")+"]";
const check=(x,m)=>{if(!x)throw Error(m)};
const nil={id:0,name:"w0",n:0n,sum:0n,us:[],head:null,lenProof:"len0"};
function writeMod(name,imports,body){
  const header=[...imports.map(x=>"import "+x),"","set_option maxRecDepth 1000000",
    "set_option maxHeartbeats 0","","namespace G16MassCompGen",
    "open G16MassCompressed G16MassWords G16MassBridge G16MassRoot G16MassPeriodicCert G16MassLengthCert G16MassRankCert",""];
  fs.writeFileSync(path.join(outdir,name+".lean"),header.concat(body,["end G16MassCompGen",""]).join("\n"));
}
function tail(idx,expr,n,deps=null){let t={idx,name:"t"+(++tid),n,deps,proof:null};defs[idx].push("def "+t.name+" : List Nat := "+expr);return t}
function node(head,t,body){let w={id:++wid,name:"w"+wid,head,t,n:t.n+1n,...body};
  defs[t.idx].push("def "+w.name+" : Word := some ("+head+","+t.name+")");return w}
function tailLen(t){if(t.proof)return t.proof;t.proof=t.name+"_len";
  if(!t.deps)defs[t.idx].push("theorem "+t.proof+" : "+t.name+".length="+t.n+" := by decide");
  else{let [a,b]=t.deps,pa=tailLen(a),pb=tailLen(b);
    defs[t.idx].push("theorem "+t.proof+" : "+t.name+".length="+t.n+" := by\n  simp only ["+t.name+",List.length_append,List.length_cons,"+pa+","+pb+"] <;> decide")}
  return t.proof}
function len(w){if(w.lenProof)return w.lenProof;let t=tailLen(w.t);
  w.lenProof=w.name+"_len";defs[w.t.idx].push("theorem "+w.lenProof+" : (list "+w.name+").length="+w.n+" := by\n  change "+w.t.name+".length+1="+w.n+"\n  rw ["+t+"] <;> decide");return w.lenProof}
function arena(){
  const idx=defs.length;defs.push([]);
  const cache=new Map(),shifted=new Map();
  function leaf(us){if(!us.length)return nil;
    const k="l:"+us.join(","),old=cache.get(k);if(old)return old;
    const t=tail(idx,fmt(us.slice(1)),BigInt(us.length-1)),w=node(us[0],t,{us,sum:us.reduce((a,b)=>a+b,0n)});
    cache.set(k,w);return w}
  function cat(a,b){if(!a.n)return b;if(!b.n)return a;
    if(a.us&&b.us&&a.us.length+b.us.length<=CHUNK)return leaf(a.us.concat(b.us));
    const k="c:"+a.id+","+b.id,old=cache.get(k);if(old)return old;
    const t=tail(idx,a.t.name+"++("+b.head+"::"+b.t.name+")",a.n+b.n-1n,[a.t,b.t]);
    const w=node(a.head,t,{a,b,sum:a.sum+b.sum});cache.set(k,w);return w}
  // A bumped word shares its exact Lean tail definition. The simulation
  // decomposition is changed only along its left spine.
  function bump(w,d){if(!d||!w.n)return w;
    const k=w.id+","+d,old=shifted.get(k);if(old)return old;
    let body=w.us?{us:[w.head+d,...w.us.slice(1)]}:{a:bump(w.a,d),b:w.b};
    const v=node(w.head+d,w.t,{...body,sum:w.sum+d});shifted.set(k,v);return v}
  function rep(w,k){let r=nil;for(let i=0;i<k;i++)r=cat(r,w);return r}
  return {idx,leaf,cat,bump,rep,size:()=>cache.size+shifted.size}
}
function* values(w){const s=[w];while(s.length){const v=s.pop();if(!v.n)continue;
  if(v.us)yield* v.us;else s.push(v.b,v.a)}}
function direct(w,x,a,collect=true){let out=[],ranks=[],j=0;for(const u of values(w)){
  let z=x+u,e=z&1n,y=(z-2n+5n*e)/2n;a+=z-y;x=y;j++;
  if(!e){if(collect)out.push(a);ranks.push(j);a=0n}}
  return {x,b:a,out,ranks}}
function evaluator(b){
  const memo=new Map();let scalar=0;const pr=proofs[b.idx-1];
  function get(w,x){
    if(!w.n)return {x,b:0n,o:nil,proof:"(eval_nil "+x+")"};
    const key=w.id+","+x,old=memo.get(key);if(old)return old;
    let r,proof;
    if(w.us){const d=direct(w,x,0n);scalar+=w.us.length;r={x:d.x,b:d.b,o:b.leaf(d.out)};proof="rfl"}
    else{
      const l=get(w.a,x),rr=get(w.b,l.x);
      r={x:rr.x,b:rr.o.n?rr.b:l.b+rr.b,o:b.cat(l.o,b.bump(rr.o,l.b))};
      proof="eval_cat "+l.proof+" "+rr.proof;
    }
    check(r.x+r.b+r.o.sum===x+w.sum,"transfer flux");
    r.proof="ev"+(++eid);
    pr.push("theorem "+r.proof+" : Eval "+w.name+" "+x+" "+r.x+" "+r.b+" "+r.o.name+" := "+proof);
    memo.set(key,r);return r
  }
  return {get,size:()=>memo.size,scalar:()=>scalar}
}
function split(a,w,n){
  check(n>=0n&&n<=w.n,"split bound");let p,s,proof;
  if(n===0n){p=nil;s=w;proof="rfl"}
  else if(n===w.n){p=w;s=nil;proof="(List.append_nil _).symm"}
  else if(w.us){p=a.leaf(w.us.slice(0,Number(n)));s=a.leaf(w.us.slice(Number(n)));proof="by decide"}
  else if(n<=w.a.n){
    const t=split(a,w.a,n);p=t.p;s=a.cat(t.s,w.b);
    proof="split_cat_left (l:="+w.a.name+") (r:="+w.b.name+") (p:="+p.name+") (s:="+t.s.name+") "+t.proof
  }else{
    const t=split(a,w.b,n-w.a.n);p=a.cat(w.a,t.p);s=t.s;
    proof="split_cat_right (l:="+w.a.name+") (r:="+w.b.name+") (p:="+t.p.name+") (s:="+s.name+") "+t.proof
  }
  const id="sp"+(++sid);proofs[a.idx].push("theorem "+id+" : list "+w.name+"=list "+p.name+"++list "+s.name+" := "+proof);
  return {p,s,proof:id}
}
function equalWord(w,us){if(w.n!==BigInt(us.length))return false;let j=0;for(const u of values(w))if(u!==us[j++])return false;return true}
writeMod("G16MassCompCommon",["G16MassRankCert"],["def w0 : Word := none","theorem len0 : (list w0).length=0 := rfl"]);
let a=arena(),p=a.leaf([25n,18n,75n]),q=a.leaf([64n]),rows=[];
for(let i=0;i<D;i++){
  check(p.n&&p.head!==6n&&q.n,"gate or silence at depth "+i);
  proofs.push([]);
  const b=arena(),E=evaluator(b),get=E.get,t=get(p,0n),seen=new Map();
  let x=t.x,A=t.b,s=-1,c=-1;
  for(let j=0;j<64;j++){
    const k=x+","+A;if(seen.has(k)){s=seen.get(k);c=j-s;break}
    seen.set(k,j);const r=get(q,x);x=r.x;A=r.o.n?r.b:A+r.b;
  }
  check(c>0,"boundary cycle cap");
  let seed=a.cat(p,a.rep(q,s)),cycle=a.rep(q,c),sr=get(seed,0n),cr=get(cycle,x);
  let P=sr.o,Q=b.bump(cr.o,A);
  if(!P.n&&Q.n){s+=c;seed=a.cat(p,a.rep(q,s));sr=get(seed,0n);P=sr.o}
  check(P.n&&Q.n,"silent output: separate trap certificate required");
  check(sr.x===x&&sr.b===A&&cr.x===x&&cr.b===A,"closed pair");
  // Independent expanded check where affordable. Above the cap, exact
  // transfer and rank proof terms, not an expanded reference scan, certify
  // the row. The rank operations below consume compressed input nodes.
  if(seed.n<=BigInt(CAP)){
    const ds=direct(seed,0n,0n);
    check(ds.x===x&&ds.b===A&&equalWord(P,ds.out),"independent direct seed");
    checkRanks(E,seed,0n,ds.ranks);
  }
  if(cycle.n<=BigInt(CAP)){
    const dc=direct(cycle,x,A);
    check(dc.x===x&&dc.b===A&&equalWord(Q,dc.out),"independent direct cycle");
    checkRanks(E,cycle,x,dc.ranks);
  }
  const hseed="seed"+i,hcycle="cycle"+i;
  proofs[i].push("theorem "+hseed+" : Eval (cat "+p.name+" (rep "+q.name+" "+s+")) 0 "+x+" "+A+" "+P.name+" := "+sr.proof,
       "theorem "+hcycle+" : G16MassWords.run "+x+" "+A+" (list (rep "+q.name+" "+c+"))=("+x+","+A+",list "+Q.name+") :=\n  eval_with_pending "+cr.proof+" "+A,
       "theorem layer"+i+" {d : Nat} (h : DepthCert d (list "+P.name+") (list "+Q.name+")) : DepthCert (d+1) (list "+p.name+") (list "+q.name+") :=\n  cert_step (u:="+p.head+") (by rfl) (by decide) (by decide) "+hseed+" "+hcycle+" h");
  rows.push({i,a,b,E,p,q,P,Q,seed,cycle,s,c,x,A,hseed,hcycle,});
  console.log(JSON.stringify({depth:i+1,p:P.n.toString(),q:Q.n.toString(),head:P.head.toString(),nodes:b.size(),queries:E.size(),scalar:E.scalar(),seed:seed.n.toString(),cycle:cycle.n.toString()}));
  a=b;p=P;q=Q;
}
// Count active emissions within the first n input groups without expanding
// the full block. Initial pending mass cannot change this count.
function rankCount(E,w,x,n){
  check(n>=0n&&n<=w.n,"rank prefix range");
  if(n===0n)return 0n;
  if(n===w.n)return E.get(w,x).o.n;
  if(w.us){let c=0n;for(let i=0;i<Number(n);i++){
    const z=x+w.us[i],e=z&1n;x=(z-2n+5n*e)/2n;if(!e)c++;
  }return c}
  if(n<=w.a.n)return rankCount(E,w.a,x,n);
  const l=E.get(w.a,x);
  return l.o.n+rankCount(E,w.b,l.x,n-w.a.n);
}
// Select the exact 1-based input position of the j-th active emission.
// Each interior step uses one cached transfer for its left child.
function selectRank(E,w,x,j){
  check(j>0n&&j<=E.get(w,x).o.n,"rank select range");
  let off=0n;
  while(!w.us){
    const l=E.get(w.a,x);
    if(j<=l.o.n)w=w.a;
    else{j-=l.o.n;off+=w.a.n;x=l.x;w=w.b}
  }
  for(let i=0;i<w.us.length;i++){
    const z=x+w.us[i],e=z&1n;x=(z-2n+5n*e)/2n;
    if(!e&&--j===0n)return off+BigInt(i+1);
  }
  throw Error("rank select invariant");
}
function checkRanks(E,w,x,ranks){
  const n=BigInt(ranks.length);
  check(rankCount(E,w,x,w.n)===n,"full rank");
  for(let i=0;i<32&&n>0n;i++){
    const j=1n+(n-1n)*BigInt(i)/31n;
    const pos=selectRank(E,w,x,j);
    check(pos===BigInt(ranks[Number(j-1n)]),"independent rank select");
    check(rankCount(E,w,x,pos)===j&&rankCount(E,w,x,pos-1n)===j-1n,"adjacent rank");
  }
}
function count(k,details=false){let n=k+3n,res=[];
  for(const r of rows){let n0=n,short=n<=r.seed.n,m=0n,rem;
    if(short){rem=n;n=rankCount(r.E,r.seed,0n,rem)}
    else{let off=n-r.seed.n;m=off/r.cycle.n;rem=off%r.cycle.n;n=r.P.n+m*r.Q.n+rankCount(r.E,r.cycle,r.x,rem)}
    if(details)res.push({r,n0,n,short,m,rem})
  }return details?res:n}
// Invert rank in each exact periodic row; the least input length that
// produces j outputs is one indexed active emission, including seed/cycle.
function inverseRank(r,j){
  check(j>0n,"positive output rank");
  if(j<=r.P.n)return selectRank(r.E,r.seed,0n,j);
  const off=j-r.P.n-1n,m=off/r.Q.n,v=off%r.Q.n;
  return r.seed.n+m*r.cycle.n+selectRank(r.E,r.cycle,r.x,v+1n);
}
let first=1n;
for(let i=D-1;i>=0;i--)first=inverseRank(rows[i],first);
check(first>3n,"depth not enough");
const h=first-3n,k=h-1n;
check(count(k)===0n&&count(h)===1n,"adjacent inverse rank");
const finalLines=[];

function exactWitness(k,tag){
const detail=count(k,true);
for(const z of detail){
  const {r,n0,n,short,m,rem}=z,i=r.i,W=short?r.seed:r.cycle;
  lines=proofs[i];
  const sp=split(r.a,W,rem),rr=r.E.get(sp.p,short?0n:r.x);
  const a0=short?0n:r.A,o=r.b.bump(rr.o,a0),pend=rr.o.n?rr.b:a0+rr.b;
  check((short?o.n:r.P.n+m*r.Q.n+o.n)===n,"partial count");
  const er="remrun"+tag+i,pr="rempref"+tag+i,lr=len(sp.p),lo=len(o);
  push("theorem "+er+" : G16MassWords.run "+(short?0n:r.x)+" "+a0+" (list "+sp.p.name+")=("+rr.x+","+pend+",list "+o.name+") :=\n  eval_with_pending "+rr.proof+" "+a0);
  const full=short?"list "+r.p.name+"++repeatWord (list "+r.q.name+") "+r.s:"repeatWord (list "+r.q.name+") "+r.c;
  push("theorem "+pr+" : Pref (list "+sp.p.name+") ("+full+") := by\n  refine ⟨list "+sp.s.name+",?_⟩\n  have he : list "+(short?"(cat "+r.p.name+" (rep "+r.q.name+" "+r.s+"))":"(rep "+r.q.name+" "+r.c+")")+"=list "+sp.p.name+"++list "+sp.s.name+" := "+sp.proof+"\n  simpa only [list_cat,list_rep] using he");
  push("theorem rank"+tag+i+" (w : List Nat) (hw : Represents (list "+r.p.name+") (list "+r.q.name+") w) (hl : w.length="+n0+") : (massNext w).length="+n+" := by");
  if(short){
    push("  have h := short_length_exact "+pr+" "+er+" hw (by rw ["+lr+"]; exact hl)","  rw ["+lo+"] at h","  exact h");
  }else{
    const lp=len(r.p),lq=len(r.q),lP=len(r.P),lQ=len(r.Q);
    push("  have he : (list "+r.p.name+").length+"+r.s+"*(list "+r.q.name+").length+"+m+"*("+r.c+"*(list "+r.q.name+").length)+(list "+sp.p.name+").length="+n0+" := by\n    rw ["+lp+","+lq+","+lr+"] <;> decide",
         "  have ho : (list "+r.P.name+").length+"+m+"*(list "+r.Q.name+").length+(list "+o.name+").length="+n+" := by\n    rw ["+lP+","+lQ+","+lo+"] <;> decide",
         "  have hs : G16MassWords.run 0 0 (list "+r.p.name+"++repeatWord (list "+r.q.name+") "+r.s+")=("+r.x+","+r.A+",list "+r.P.name+") := by simpa only [Eval,list_cat,list_rep] using "+r.hseed,
         "  have hc : G16MassWords.run "+r.x+" "+r.A+" (repeatWord (list "+r.q.name+") "+r.c+")=("+r.x+","+r.A+",list "+r.Q.name+") := by simpa only [list_rep] using "+r.hcycle,
         "  have h := output_length_exact (m:="+m+") hs hc "+er+" "+pr+" hw (by rw [he]; exact hl)","  rw [ho] at h","  exact h")
  }
}
lines=finalLines;
for(let i=D-1;i>=0;i--){
  const z=detail[i],r=z.r;
  push("theorem finish"+tag+i+" (w : List Nat) (hw : Represents (list "+r.p.name+") (list "+r.q.name+") w) (hl : w.length="+z.n0+") : (iter "+(D-i)+" w).length="+detail.at(-1).n+" := by",
    "  have h := rank"+tag+i+" w hw hl");
  if(i===D-1)push("  exact h");
  else push("  have hs : G16MassWords.run 0 0 (list "+r.p.name+"++repeatWord (list "+r.q.name+") "+r.s+")=("+r.x+","+r.A+",list "+r.P.name+") := by simpa only [Eval,list_cat,list_rep] using "+r.hseed,
    "  have hc : G16MassWords.run "+r.x+" "+r.A+" (repeatWord (list "+r.q.name+") "+r.c+")=("+r.x+","+r.A+",list "+r.Q.name+") := by simpa only [list_rep] using "+r.hcycle,
    "  have hr := lift_rep (by decide : 0<"+r.c+") hs hc hw",
    "  exact finish"+tag+(i+1)+" (massNext w) hr h");
}
return detail;
}
const detail=exactWitness(k,'A');
const next=exactWitness(h,'B');
lines=finalLines;
const root=rows[0],last=rows.at(-1),N=15n+8n*k;
push("theorem depth_cert : DepthCert "+D+" (list "+root.p.name+") (list "+root.q.name+") :=\n  "+Array.from({length:D},(_,i)=>"layer"+i+" (").join("")+"DepthCert.zero (list "+last.P.name+") (list "+last.Q.name+")"+")".repeat(D),
  "theorem root_safe_depth : ∀ k,sixAvoid "+D+" (rootPrefix k) :=\n  cert_root_safe "+D+" depth_cert",
  "theorem root_empty : iter "+D+" (rootPrefix "+k+")=[] := List.length_eq_zero_iff.mp (finishA0 (rootPrefix "+k+") (root_repr "+k+") (by rw [G16MassCompressed.root_length]; decide))",
  "theorem root_live : iter "+D+" (rootPrefix "+h+")≠[] := by\n  intro he\n  have hl := finishB0 (rootPrefix "+h+") (root_repr "+h+") (by rw [G16MassCompressed.root_length]; decide)\n  rw [he] at hl\n  simp at hl",
  "theorem first_live : FirstLive "+D+" "+h+" := firstLive_of_adjacent "+D+" "+k+" root_empty root_live",
  "theorem source_safe : prefixSafe "+N+" := root_prefixSafe_of_empty "+k+" "+D+" (root_safe_depth "+k+") root_empty",
  "#print axioms root_safe_depth","#print axioms source_safe","#print axioms first_live","#check source_safe","#check first_live");
for(let i=0;i<defs.length;i++)writeMod(wordMod(i),["G16MassCompCommon"],defs[i]);
for(let i=0;i<proofs.length;i++)writeMod(layerMod(i),[wordMod(i),wordMod(i+1)],proofs[i]);
writeMod("G16MassCompHorizon",proofs.map((_,i)=>layerMod(i)),lines);
const receipt={depth:D,chunk:CHUNK,k:k.toString(),sourceRows:N.toString(),nextK:h.toString(),nodes:wid,transfers:eid,splits:sid,counts:detail.map(z=>[z.n0.toString(),z.n.toString()]),nextCounts:next.map(z=>[z.n0.toString(),z.n.toString()])};
fs.writeFileSync(path.join(outdir,"compressed-receipt.json"),JSON.stringify(receipt,null,2)+"\n");
console.log(JSON.stringify(receipt));
