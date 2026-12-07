/* Replay local discovery without any repeated descriptor search.
   Each symbol corresponds to one exact DFS-classified literal; SHA-256 of
   the complete ordered literal-key list binds its position. Unknown markers
   must be replaced only on the exact literal in the residual roster. */
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto"),
  d=require("./discover.cjs"),e=require("./ancestor5.cjs"),emitter=require("./emit_ancestor.cjs"),grouped=require("./grouped_far.cjs");
const alphabet="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz!#$%&()*+,-.:;<=>?@[]^_";
const family=process.argv[2],move=Number(process.argv[3]),dest=process.argv[4],id=String(move).padStart(2,"0");
if(!/^[fa][0-9][0-9]$/.test(family)||!Number.isInteger(move)||move<0||move>23)throw Error("bad replay selection");
const cfg=JSON.parse(fs.readFileSync(path.join(__dirname,"ancestor6-recipes",family,"compact.json"),"utf8"));
const specs=d.baseSpecs(),stream=cfg.streams[move],extra=new Map(cfg.extra),seen=[];
if(specs.length!==74||cfg.family!==family||cfg.streams.length!==24||cfg.keys.length!==24||extra.size!==cfg.extra.length)throw Error("invalid compact recipe");
const consumed=[];
const previous=new Proxy(Object.create(null),{get(o,t){
  if(Object.hasOwn(o,t))return o[t];
  const i=alphabet.indexOf(stream[seen.length]??"");
  if(seen.length>=stream.length||i<0||i>75)throw Error("recipe stream exhausted at "+t);
  seen.push(t);
  let r;
  if(i<74)r=["far",specs[i],12000];
  else if(i===75)r=["scan",20000];
  else {
    if(!extra.has(t))throw Error("missing exact residual refinement "+t);
    r=extra.get(t);
    if(r[0]==="scan"){
      if(r.length!==2||!Number.isInteger(r[1]))throw Error("invalid targeted scan "+t);
      const p=d.parse(t),v=d.scan(p,r[1]);
      // A late query at the only remaining hole is a last-hole cut,
      // not a tree-changing split. The receiving checker still proves it.
      if(v[0]!=="cycle"&&!(v[0]==="hole"&&p.filter(x=>x<0).length===1&&v[1]+2<=e.BOUND))
        throw Error("tree-changing targeted scan "+t);
    }else if(!["far","unknown"].includes(r[0]))throw Error("unexpected tree-changing refinement");
    consumed.push(t);
  }
  o[t]=r;return r;
}});
const tag=family.toUpperCase(),prefix="Raw133A10"+tag+"X",namespace="BB6.Agent10Raw133"+tag+"X",branchPrefix="Raw133A10"+tag+"Branch";
const opts={root:cfg.root,target:cfg.root,slot:cfg.slot,query:cfg.query,fastOnly:true,noCert:false,limit:12000,fallback:20000,extraSpecCount:0,cutBudget:240,prefix,namespace,branchPrefix};
let summary=null;
opts.emitBank=(batch,prefix,namespace,d)=>{let g=grouped.emitBank(batch,prefix,namespace,d,e);summary=g.summary;return g};
const b=e.buildBranch(d,move,opts,previous);
if(seen.length!==stream.length||crypto.createHash("sha256").update(seen.join("\n")).digest("hex")!==cfg.keys[move])throw Error("ordered literal keys changed "+id);
const expected=consumed.filter(t=>extra.get(t)[0]==="unknown");
const child=d.parse(cfg.root);child[cfg.slot]=move;
if(b.child!==d.show(child)||JSON.stringify(b.residual)!==JSON.stringify(expected))throw Error("exact branch roster changed "+id);
const out=e.emitBranch(d,emitter,b,opts);
fs.mkdirSync(dest,{recursive:true});
for(const [name,s] of Object.entries(out)){
  if(/\bNaN\b/.test(s))throw Error("invalid generated Lean literal in "+name);
  fs.writeFileSync(path.join(dest,name),s);
}
fs.writeFileSync(path.join(dest,"recipe.json"),JSON.stringify({move:id,child:b.child,stats:b.stats,maxQuery:b.maxQuery,maxStates:b.maxStates,residual:b.residual,refinements:consumed,sharing:summary},null,2)+"\n");
