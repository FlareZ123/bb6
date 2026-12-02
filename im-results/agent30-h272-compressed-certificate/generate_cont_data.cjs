#!/usr/bin/env node
// Produce compact, kernel-reflected proof DAG data. Search and guard pruning
// are untrusted; H272ContDAG verifies the local obligations and every edge.
function generate(v,name="H272ContData",shard=100) {
  const files={}, mods=[], byId=new Map(v.records.map(r=>[r.id,r]));
  const wanted=new Set();
  function use(id){if(wanted.has(id))return;wanted.add(id);const r=byId.get(id);if(!r)throw Error("missing "+id);for(const a of r.actions)if(a.kind==="child")use(a.id);}
  for(const a of v.route)if(a.id!==undefined)use(a.id);
  const recs=[...wanted].sort((a,b)=>a-b).map(i=>byId.get(i)),ord=new Map(recs.map((r,i)=>[r.id,i]));
  const head=(imports)=>imports.map(x=>"import "+x+"\n").join("")+
      "\nnamespace "+name+"\nopen H272Region H272Continuation H272Guard3 H272ContApply H272ContDAG\n"+
      "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n";
  const tail="end "+name+"\n";
  const num=n=>n<0n?"("+n+")":""+n;
  const tup=xs=>"⟨"+xs.map(num).join(",")+"⟩";
  const dec="(by decide +kernel)";
  function fourth(n){if(n%4n)throw Error("nonintegral quarter "+n);return n/4n;}
  function rle(w){let out=[];for(let i=0;i<w.length;){if(w[i]==="D"){let j=i+1;while(w[j]==="D")j++;out.push(".ds "+(j-i));i=j;}else out.push(".one ."+w[i++]);}return "["+out.join(",")+"]";}
  function info(r){const b=r.box,reg="⟨"+tup([b.q,b.wl,b.wh,b.bl,b.bh,b.gm,b.gx])+","+r.rs+","+r.rb+",["+r.extra.map(tup).join(",")+"]⟩";
    return "⟨"+[reg,r.z,r.c,r.ds,r.res,fourth(r.need),fourth(r.d),num(r.dethi??-1n)].join(",")+"⟩";}
  let edges=0;
  function node(r){
    const actions=r.actions.map(a=>{
      if(a.kind==="child"){edges++;const j=ord.get(r.id)-1-ord.get(a.id);if(j<0)throw Error("forward child");return ".child ."+a.l+" "+j;}
      if(a.kind==="stop")return (a.other?".alternate .":".same .")+a.l+" "+fourth(a.ds)+" "+a.q;
      throw Error("unknown action");
    });return "⟨"+info(r)+",["+actions.join(",")+"]⟩";}
  let prev=null,env="[]",sound="empty_sound";
  for(let i=0;i<recs.length;i+=shard){
    const group=recs.slice(i,i+shard), k=i/shard, mod=name+"Part"+k;
    let s=head([prev??"H272ContDAG"]);
    s+="def ns"+k+" : List Node := [\n"+group.map(node).join(",\n")+"\n]\n";
    s+="def es"+k+" : List Meta := extend "+env+" ns"+k+"\n";
    s+="theorem es"+k+"_sound : EnvSound es"+k+" := check_nodes_sound "+sound+" (by decide +kernel : checkNodes "+env+" ns"+k+" = true)\n";
    files[mod+".lean"]=s+tail;mods.push(mod);prev=mod;env="es"+k;sound=env+"_sound";
  }
  let root=head([prev??"H272ContDAG"]);
  for(let i=0;i<v.route.length;i++){
    const a=v.route[i], next=i+1<v.route.length?v.route[i+1]:v.stats,dest=a.s+a.d;
    if(next.s!==dest)throw Error("bad route endpoint");
    if(a.id!==undefined){
      const r=byId.get(a.id);if(next.z!==a.z||r.c!==0n)throw Error("bad root");
      const alt=r.dethi??-1n;
      root+="def m"+i+" : Meta := "+info(r)+"\n";
      if(alt>=0n){
        let e=a.env;if(!e||e.d!==r.ds||e.z!==a.z)throw Error("bad root environment");
        root+="def det"+i+" : ResetSummary := "+tup([28n-a.z,a.z,e.lo,e.hi,e.d])+"\n";
        root+="theorem det"+i+"Sound : det"+i+".Sound := sweep_sound (w := "+rle(e.w)+") "+dec+"\n";
      }
      root+="theorem root"+i+" : Rch (resetPoint "+a.z+" "+a.s+") (resetPoint "+a.z+" "+dest+") := by\n"+
        "  have hd : Detour "+a.z+" "+a.s+" "+r.ds+" "+r.res+" "+num(alt)+" := "+
        (alt>=0n?"detour_of_summary det"+i+"Sound "+dec:"no_detour "+dec)+"\n"+
        "  exact env_root (i := "+(recs.length-1-ord.get(a.id))+") (m := m"+i+") "+sound+" "+dec+" "+dec+" "+dec+" hd\n";
    }else{
      root+="def det"+i+" : ResetSummary := "+tup([a.z,next.z,a.s,a.s,a.d])+"\n";
      root+="theorem det"+i+"Sound : det"+i+".Sound := sweep_sound (w := "+rle(a.w)+") "+dec+"\n";
      root+="theorem root"+i+" : Rch (resetPoint "+a.z+" "+a.s+") (resetPoint "+next.z+" "+dest+") := reset_use_sound det"+i+"Sound (n := 1) "+dec+"\n";
    }
  }
  const routeTerms=v.route.map((_,i)=>"root"+i);
  const join=xs=>xs.length===1?xs[0]:"(rch_trans "+join(xs.slice(0,xs.length>>1))+" "+join(xs.slice(xs.length>>1))+")";
  if(!routeTerms.length)throw Error("empty route");
  root+="theorem checkedPath : Rch (resetPoint "+v.route[0].z+" "+v.route[0].s+") (resetPoint "+v.stats.z+" "+v.stats.s+") :=\n  "+join(routeTerms)+"\n#print axioms checkedPath\n"+tail;
  files[name+".lean"]=root;mods.push(name);
  return {files,mods,stats:{...v.stats,usedRecords:recs.length,childEdges:edges,modules:mods.length}};
}
if(require.main===module){
  const {recursiveBlocks}=require("./recursive_blocks.cjs"),fs=require("node:fs"),path=require("node:path");
  const out=process.argv[2]??".",nodes=Number(process.argv[3]??"3000"),name=process.argv[4]??"H272ContData",start=BigInt(process.argv[5]??"19574889183"),z=BigInt(process.argv[6]??"6"),target=BigInt(process.argv[7]??"1000000000000"),maxRoot=Number(process.argv[8]??"1");
  const v=recursiveBlocks(z,start,target,{maxNodes:nodes,maxRoot,wide:true,maxChildren:12}),g=generate(v,name,Number(process.argv[9]??"70"));
  fs.mkdirSync(out,{recursive:true});
  for(const [f,s] of Object.entries(g.files))fs.writeFileSync(path.join(out,f),s);
  console.log(JSON.stringify({stats:g.stats,mods:g.mods},(_,v)=>typeof v==="bigint"?v.toString():v,2));
}
module.exports={generate};
