#!/usr/bin/env node
// Untrusted proof producer. All guards, map images, repetitions, source
// words, and endpoint joins are independently checked in Lean's kernel.
function generate(v,name="H272ContPilot",shard=50) {
  const files={}, mods=[], byId=new Map(v.records.map(r=>[r.id,r]));
  const wanted=new Set();
  function use(id){if(wanted.has(id))return;wanted.add(id);const r=byId.get(id);if(!r)throw Error("missing "+id);for(const a of r.actions)if(a.kind==="child")use(a.id);}
  for(const a of v.route)if(a.id!==undefined)use(a.id);
  const recs=[...wanted].sort((a,b)=>a-b).map(i=>byId.get(i));
  const head=(imports)=>[...new Set(imports)].map(x=>"import "+x+"\n").join("")+
      "\nnamespace "+name+"\nopen H272Region H272Continuation H272Guard3 H272ContApply\n"+
      "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n";
  const tail="end "+name+"\n";
  const num=n=>n<0n?"("+n+")":""+n;
  const tup=xs=>"⟨"+xs.map(num).join(",")+"⟩";
  const dec="(by decide +kernel)";
  function fourth(n){if(n%4n)throw Error("nonintegral quarter "+n);return n/4n;}
  function rle(w){let out=[];for(let i=0;i<w.length;){if(w[i]==="D"){let j=i+1;while(w[j]==="D")j++;out.push(".ds "+(j-i));i=j;}else out.push(".one ."+w[i++]);}return "["+out.join(",")+"]";}
  function region(r){const b=r.box;return "def p"+r.id+" : Poly := ⟨"+tup([b.q,b.wl,b.wh,b.bl,b.bh,b.gm,b.gx])+","+r.rs+","+r.rb+",["+r.extra.map(tup).join(",")+"]⟩\n";}
  function proof(r){
    const alt=r.dethi??-1n;
    let s=region(r)+"theorem c"+r.id+" : Cont p"+r.id+".Holds "+r.z+" "+r.c+" "+r.ds+" "+r.res+" "+fourth(r.need)+" "+fourth(r.d)+" "+num(alt)+" := by\n"+
      "  intro B l hc hr hp hd\n";
    const terms=[];
    for(const [i,a] of r.actions.entries()){
      const off=fourth(a.offset), pre="  have h"+i+" := ", common=" (r := p"+r.id+") (off := "+off+") (a := ."+a.l+")";
      let body;
      if(a.kind==="child"){
        const c=byId.get(a.id);
        if(c.ds!==r.ds||c.res!==r.res||c.z!==r.z)throw Error("environment mismatch");
        body="child_at"+common+" (c := "+r.c+") c"+c.id+" "+Array(4).fill(dec).join(" ");
      }else if(a.kind==="stop"){
        if(a.other)body="alt_at"+common+" (d := "+fourth(a.ds)+") (q := "+a.q+") "+Array(7).fill(dec).join(" ");
        else body="same_at"+common+" (d := "+fourth(a.ds)+") (q := "+a.q+") "+Array(4).fill(dec).join(" ");
      }else throw Error("unknown action");
      s+=pre+body+" hc hr hp hd\n";
      terms.push("h"+i);
    }
    const join=(xs)=>xs.length===1?xs[0]:"(rch_trans "+join(xs.slice(0,xs.length>>1))+" "+join(xs.slice(xs.length>>1))+")";
    return s+"  simpa using "+join(terms)+"\n";
  }
  let prev=null, owner=new Map();
  for(let i=0;i<recs.length;i+=shard){
    const group=recs.slice(i,i+shard), mod=name+"Part"+(i/shard);
    // Previous module transitively imports all earlier records.
    const s=head([prev??"H272ContApply"])+group.map(proof).join("\n")+tail;
    files[mod+".lean"]=s;mods.push(mod);prev=mod;
  }
  let root=head([prev??"H272ContApply"]);
  for(let i=0;i<v.route.length;i++){
    const a=v.route[i], next=i+1<v.route.length?v.route[i+1]:v.stats;
    const dest=a.s+a.d;
    if(next.s!==dest)throw Error("bad route endpoint");
    if(a.id!==undefined){
      const r=byId.get(a.id);if(next.z!==a.z||r.c!==0n)throw Error("bad root");
      const alt=r.dethi??-1n;
      if(alt>=0n){
        let e=a.env;if(!e||e.d!==r.ds||e.z!==a.z)throw Error("bad root environment");
        root+="def e"+i+" : ResetSummary := "+tup([28n-a.z,a.z,e.lo,e.hi,e.d])+"\n";
        root+="theorem es"+i+" : e"+i+".Sound := sweep_sound (w := "+rle(e.w)+") "+dec+"\n";
      }
      root+="theorem root"+i+" : Rch (resetPoint "+a.z+" "+a.s+") (resetPoint "+a.z+" "+dest+") := by\n"+
        "  have hd : Detour "+a.z+" "+a.s+" "+r.ds+" "+r.res+" "+num(alt)+" := "+
        (alt>=0n?"detour_of_summary es"+i+" "+dec:"no_detour "+dec)+"\n"+
        "  exact cont_root c"+a.id+" (mem_sound "+dec+") hd\n";
    }else{
      root+="def e"+i+" : ResetSummary := "+tup([a.z,next.z,a.s,a.s,a.d])+"\n";
      root+="theorem es"+i+" : e"+i+".Sound := sweep_sound (w := "+rle(a.w)+") "+dec+"\n";
      root+="theorem root"+i+" : Rch (resetPoint "+a.z+" "+a.s+") (resetPoint "+next.z+" "+dest+") := reset_use_sound es"+i+" (n := 1) "+dec+"\n";
    }
  }
  const routeTerms=v.route.map((_,i)=>"root"+i);
  const join=xs=>xs.length===1?xs[0]:"(rch_trans "+join(xs.slice(0,xs.length>>1))+" "+join(xs.slice(xs.length>>1))+")";
  if(!routeTerms.length)throw Error("empty route");
  root+="theorem checkedPath : Rch (resetPoint "+v.route[0].z+" "+v.route[0].s+") (resetPoint "+v.stats.z+" "+v.stats.s+") :=\n  "+join(routeTerms)+"\n#print axioms checkedPath\n"+tail;
  files[name+".lean"]=root;mods.push(name);
  return {files,mods,stats:{...v.stats,usedRecords:recs.length,modules:mods.length}};
}
if(require.main===module){
  const {recursiveBlocks}=require("./recursive_blocks.cjs"),fs=require("node:fs"),path=require("node:path");
  const out=process.argv[2]??".",nodes=Number(process.argv[3]??"1000"),name=process.argv[4]??"H272ContPilot",start=BigInt(process.argv[5]??"19574889183"),z=BigInt(process.argv[6]??"6"),target=BigInt(process.argv[7]??"1000000000000"),maxRoot=Number(process.argv[8]??"1");
  const v=recursiveBlocks(z,start,target,{maxNodes:nodes,maxRoot}),g=generate(v,name);
  fs.mkdirSync(out,{recursive:true});
  for(const [f,s] of Object.entries(g.files))fs.writeFileSync(path.join(out,f),s);
  console.log(JSON.stringify({stats:g.stats,mods:g.mods},(_,v)=>typeof v==="bigint"?v.toString():v,2));
}
module.exports={generate};
