/* Exact first-hole discovery/replay for the immediate H272 five-hole ancestor.
 * Discovery is untrusted. Lean validates every emitted cut and FAR certificate.
 * The B1=1RA child is an already accepted Cover, not rescanned.
 */
const ROOT="1RB0LF1RC---0RD---1LE---0LA------1LA";
const TARGET="1RB0LF1RC1RA0RD---1LE---0LA------1LA";
const BOUND=1000000, HORIZON=1000, LONG=20000, LIMIT=20000;
function phaseBlocks(w,n,c,m){
  function pushBlock(rs,v){
    if(!rs.length&&v===0)return [];
    if(rs.length&&rs[0][0]===v){let j=rs[0][1];return [[v,j<c+m-1?j+1:c],...rs.slice(1)]}
    return [[v,1],...rs.slice(0,n-1)];
  }
  return [Array.from({length:w},()=>[0,[]]),(x,b)=>{
    let [v,rs]=x.at(-1);
    return [[0,pushBlock(rs,2*v+b)],...x.slice(0,-1).map(([v,rs])=>[2*v+b,rs])];
  },JSON.stringify];
}
// Push-invariant modular statistics of a finite stack (leading blank zeros
// are invisible). Pair counts use the previous nearby bit from the gram.
function modGram(k,m,mode){
  return [[0,0],([g,n],b)=>{
    const g2=(2*g+b)&((1<<k)-1);
    const n2=mode==="value"?(2*n+b)%m:
      (n+(mode==="ones"?b:((g2&3)===Number(mode))))%m;
    return [g2,n2];
  },JSON.stringify];
}
function modSpecs(){
  const out=[];
  for(const mode of ["ones","value","1","2","3"])
    for(let m=2;m<=9;m++)for(let k=2;k<=8;k++)out.push(["modGram",k,m,mode]);
  return out;
}
// Combine run/block-run structure with a modular stack statistic. The
// nonblank flag distinguishes empty stacks and makes finite-length parity
// invariant under padding by leading blank zeros.
function modStack(d,base,m,mode){
  const x=d[base[0]](...base.slice(1));
  const y=[[0,0,false],([g,n,z],b)=>{
    const g2=(g*2+b)&7;
    const n2=mode==="len"?(n+(z||b))%m:mode==="value"?(n*2+b)%m:
      (n+(mode==="ones"?b:((g2&3)===Number(mode))))%m;
    return [g2,n2,z||!!b];
  },JSON.stringify];
  return [[x[0],y[0]],([u,v],b)=>[x[1](u,b),y[1](v,b)],JSON.stringify];
}
function modStackSpecs(){
  const base=[];
  for(let n=1;n<=4;n++)for(let c=1;c<=3;c++)for(let m=1;m<=4;m++)base.push(["rle",n,c,m]);
  for(let w=2;w<=4;w++)for(let n=1;n<=2;n++)for(let c=1;c<=2;c++)for(let m=1;m<=3;m++)base.push(["blockRle",w,n,c,m]);
  const out=[];
  for(const x of base)for(const m of [2,3,4,5,6,7,9,15])for(const mode of ["ones","value","len","1","3"])out.push(["modStack",x,m,mode]);
  return out;
}
function phaseSpecs(){
  const out=[];
  for(let w=2;w<=4;w++)for(let n=1;n<=3;n++)for(let c=1;c<=2;c++)for(let m=1;m<=3;m++)out.push(["phaseBlocks",w,n,c,m]);
  return out.sort((a,b)=>a[1]*a[2]*(a[3]+a[4]-1)-b[1]*b[2]*(b[3]+b[4]-1)||a[1]-b[1]||a[2]-b[2]||a[3]-b[3]||a[4]-b[4]);
}
// The lagged XOR transform preserves the last lag source bits.  Blank
// padding maps to a blank initial state and creates no spurious length.
function xorRle(d,lag,n,cap,mod){
  const x=d.rle(n,cap,mod);
  return [[0,x[0]],([g,s],b)=>[(2*g+b)&((1<<lag)-1),
    x[1](s,b^((g>>(lag-1))&1))],JSON.stringify];
}
// Whole-stack factor masks by position modulo m, measured from the first
// nonblank bit in the far-to-near push order.  Unlike a bounded gram,
// the record of an earlier pattern survives arbitrarily long homogeneous runs.
function positioned(k,m,g){
  const mask=(1<<g)-1,M=(1<<k)-1;
  return [[0,0,false,Array(m).fill(0)],([v,p,z,cs],b)=>{
    const x=(v*2+b)&mask,u=x&M;
    if(!z&&!b)return [0,0,false,cs];
    const a=cs.slice();a[p]|=1<<u;
    return [x,(p+1)%m,true,a];
  },JSON.stringify];
}

function buildBranch(d,x,opts={},previous=null){
  if(!Number.isInteger(x)||x<0||x>=24)throw Error("bad move");
  const rootLiteral=opts.root??ROOT, root=d.parse(rootLiteral), target=opts.target??TARGET, recipe={}, used=new Set(), far=[], open=[], residual=[], stats={};
  const replay=previous!==null, fallback=opts.fallback??LONG, limit=opts.limit??LIMIT;
  const desc={gram:d.gram,rle:d.rle,blockRle:d.blockRle,explicitPair:d.explicitPair,phaseBlocks,modGram,positioned,xorRle:(...args)=>xorRle(d,...args),modStack:(...args)=>modStack(d,...args)};
  desc.asym=(a,b)=>({asym:[desc[a[0]](...a.slice(1)),desc[b[0]](...b.slice(1))]});
  const base=d.baseSpecs(), extra=d.extraSpecs().slice(0,opts.extraSpecCount), phases=phaseSpecs();
  let maxQuery=0, maxStates=0, longScans=0;
  const inc=k=>stats[k]=(stats[k]||0)+1;
  function classify(p,t){
    if(replay){
      const r=previous[t];if(!r)throw Error("missing recipe "+t);
      used.add(t);return r;
    }
    const fast=d.far(p,base,limit);
    if(fast)return ["far",fast.spec,limit,fast.cert];
    const v=d.scan(p,fallback);longScans++;
    if(v[0]!=="open")return ["scan",fallback,v];
    if(!opts.fastOnly){
      const f=d.far(p,extra,opts.extraStateLimit??limit)||findPhase(p)||findMod(p)||findModStack(p);
      if(f)return ["far",f.spec,f.spec[0]==="blockRle"?(opts.extraStateLimit??limit):limit,f.cert];
    }
    return ["unknown"];
  }
  function findMod(p){for(const spec of modSpecs()){const cert=d.learn(p,modGram(...spec.slice(1)),limit);if(cert)return {spec,cert}}return null}
  function findModStack(p){for(const spec of modStackSpecs()){const cert=d.learn(p,modStack(d,...spec.slice(1)),limit);if(cert)return {spec,cert}}return null}
  function findPhase(p){for(const spec of phases){let cert=d.learn(p,phaseBlocks(...spec.slice(1)),limit);if(cert)return {spec,cert}}return null}
  function visit(p){
    let t=d.show(p);
    if(t===target){inc("acceptedTarget");residual.push(t);return ["target"]}
    let v=d.scan(p,HORIZON);
    if(v[0]==="open"){
      const r=classify(p,t);
      if(r[0]==="far"){
        let cert=r[3]??d.learn(p,desc[r[1][0]](...r[1].slice(1)),r[2]);
        if(!cert)throw Error("FAR replay failed "+t);
        recipe[t]=r.slice(0,3);let i=open.length;open.push(t);
        if(!opts.noCert)far.push({i,t,spec:r[1],states:cert.seen.length,cert});
        maxStates=Math.max(maxStates,cert.seen.length);inc("far");
        return ["open",t];
      }
      if(r[0]==="scan"){
        recipe[t]=r.slice(0,2);v=r[2]??d.scan(p,r[1]);
        if(v[0]==="open")throw Error("late scan replay failed "+t);
        inc("late");
      }else if(r[0]==="unknown"){
        recipe[t]=["unknown"];inc("unresolved");residual.push(t);return ["target"];
      }else throw Error("bad recipe");
    }
    const holes=p.filter(x=>x<0).length;
    if(v[0]==="hole"){
      maxQuery=Math.max(maxQuery,v[1]);
      if(v[1]+2>BOUND)throw Error("query outside checker bound");
      if(holes===1){inc("last");return ["last",v[1],v[2]]}
      inc("split");const kids=[];
      for(let y=0;y<24;y++){const c=p.slice();c[v[2]]=y;kids.push(visit(c))}
      return ["split",v[1],v[2],kids];
    }
    if(v[0]!=="cycle"&&v[0]!=="state")throw Error("unexpected scan "+v[0]);
    inc(v[0]);return v;
  }
  const p=root.slice();p[opts.slot??3]=x;
  const tree=visit(p);
  if(replay&&used.size!==Object.keys(previous).length)throw Error("unused replay recipe");
  return {x,root:rootLiteral,child:d.show(p),target,stats,maxQuery,maxStates,longScans,recipe,tree,open,far,residual};
}
function emitBranch(d,emitter,b,opts={}){
  const id=String(b.x).padStart(2,"0"), prefix=(opts.prefix??"Raw133A30A5X")+id, namespace=(opts.namespace??"BB6.Agent30Raw133A5X")+id;
  const kids=Array.from({length:24},()=>["target"]);kids[b.x]=b.tree;
  const e={root:b.root,target:b.target,tree:["split",opts.query??8,opts.slot??3,kids],open:b.open};
  const all=emitter.emitSources(e,b.far,prefix,namespace,d,opts);
  const out={};
  const adjust=s=>s.replaceAll("WeightedBound 1000","WeightedBound "+BOUND)
    .replaceAll("weighted_never 1000","weighted_never "+BOUND)
    .replaceAll(" 1000 safe"," "+BOUND+" safe")
    .replaceAll("check 1000","check "+BOUND)
    .replaceAll("zipQueryOK 1000","zipQueryOK "+BOUND);
  for(const [name,s] of Object.entries(all)){
    if(name===prefix+"Base.lean"||name.startsWith(prefix+"Far")||name.startsWith(prefix+"Kid"+id))out[name]=adjust(s);
  }
  const mv="⟨"+(b.x>=12)+","+(b.x%12>=6)+","+(b.x%6)+"⟩";
  let s="import "+prefix+"Kid"+id+"\n\nnamespace "+namespace+"\n"+
    "open BB6Coverage BB6.Agent13BlankDelay BB6.Agent47WeightedHalt BB6.Agent19HardRoot\n"+
    "open BB6.Agent46CanonicalCut BB6.Agent31ThreeHole BB6.Agent50TNFPilot\n"+
    "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n"+
    "def actualChild : PartialMachine := child "+mv+"\n"+
    "def frontier := residuals actualChild 6 kid"+id+"\n"+
    "theorem frontier_count : frontier.length = "+b.residual.length+" := by decide +kernel\n";
  if(b.residual.length===0){
    s+="theorem frontier_empty : frontier = [] := List.length_eq_zero_iff.mp frontier_count\n"+
      "theorem child_cover (B : Nat) (hb : "+BOUND+" ≤ B) : Cover (WeightedBound B) actualChild := by\n"+
      "  apply Cover.leaf\n  intro m hm\n"+
      "  apply bound_of_residuals "+BOUND+" B actualChild 6 kid"+id+" hb (by omega)\n"+
      "    (support6 actualChild) (by decide +kernel) (ordinaryParentCheck_sound _ (by decide +kernel)) checked"+id+"\n"+
      "  · intro e he m' hm'\n    change e ∈ frontier at he\n    rw [frontier_empty] at he\n    contradiction\n"+
      "  · exact BB6.Agent1Raw133.compatible_quotient_of_compatible _ _ hm\n"+
      "#print axioms child_cover\n";
  }else{
    // Exact tables (not just a count) for the residual consumer. Each table
    // must equal one of the emitted literals; no claim that they are covered.
    const tb=t=>"forgetHaltRows (literal ["+d.parse(t).map(x=>x<0?"none":"some ⟨"+(x>=12)+","+(x%12>=6)+","+(x%6)+"⟩").join(", ")+"])";
    s+="def targetTables : List PartialMachine := ["+b.residual.map(tb).join(",\n")+"]\n"+
      "theorem frontier_exact : frontier.all (fun e => targetTables.any (fun t => tableOK e.2 t)) = true := by decide +kernel\n"+
      "theorem child_cover_of_residuals (B : Nat) (hb : "+BOUND+" ≤ B)\n"+
      "    (hs : ∀ t ∈ targetTables, Cover (WeightedBound B) t) : Cover (WeightedBound B) actualChild := by\n"+
      "  apply Cover.leaf\n  intro m hm\n"+
      "  apply bound_of_residuals "+BOUND+" B actualChild 6 kid"+id+" hb (by omega)\n"+
      "    (support6 actualChild) (by decide +kernel) (ordinaryParentCheck_sound _ (by decide +kernel)) checked"+id+"\n"+
      "  · intro e he m' hm'\n    change e ∈ frontier at he\n"+
      "    obtain ⟨t,ht,heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp frontier_exact e he)\n"+
      "    have htab := tableOK_sound _ _ heq\n    exact (hs t ht).sound m' (htab ▸ hm')\n"+
      "  · exact BB6.Agent1Raw133.compatible_quotient_of_compatible _ _ hm\n"+
      "#print axioms frontier_exact\n#print axioms child_cover_of_residuals\n";
  }
  s+="#print axioms frontier_count\nend "+namespace+"\n";
  out[(opts.branchPrefix??"Raw133A30A5Branch")+id+".lean"]=s;
  return out;
}
module.exports={ROOT,TARGET,BOUND,buildBranch,emitBranch,phaseBlocks,phaseSpecs,modGram,modSpecs,modStack,modStackSpecs,positioned,xorRle};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path"),d=require("./discover.cjs"),emitter=require("./emit_ancestor.cjs");
  const x=Number(process.argv[2]),dir=process.argv[3]||path.join(__dirname,"generated-ancestor5-"+String(x).padStart(2,"0"));
  const recipePath=process.argv[4];let recipes=recipePath?JSON.parse(fs.readFileSync(recipePath,"utf8")):null;
  const b=buildBranch(d,x,{},recipes?.recipe??null);
  if(recipes&&JSON.stringify(recipes.residual)!==JSON.stringify(b.residual))throw Error("residual roster changed");
  fs.mkdirSync(dir,{recursive:true});
  for(const [name,content] of Object.entries(emitBranch(d,emitter,b)))fs.writeFileSync(path.join(dir,name),content);
  const data={x:b.x,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,recipe:b.recipe,residual:b.residual};
  fs.writeFileSync(path.join(dir,"recipe.json"),JSON.stringify(data,null,2)+"\n");
  console.log(JSON.stringify({x:b.x,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,residual:b.residual}));
}
