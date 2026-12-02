#!/usr/bin/env node
// Untrusted generator for a universal basin row. All selected proof edges
// are checked against the exact arithmetic source by sweep_sound/resetUse.
// A positive mask is never imported as a theorem or native axiom.
const {basin}=require("./backward_basin.cjs");
const fs=require("node:fs");
const path=require("node:path");
function rle(w) {
  let ops=[];
  for(let i=0;i<w.length;){
    if(w[i]==="D"){let j=i+1;while(j<w.length&&w[j]==="D")j++;ops.push(".ds "+(j-i));i=j;}
    else ops.push(".one ."+w[i++]);
  }
  return "["+ops.join(",")+"]";
}
function generate(v,rowIndex,name,shard=100) {
  const {T}=v.stats, root=v.rows[rowIndex];
  if(!root || !root.good || root.lo<root.d || root.hi-root.lo+1n<root.d)throw Error("not a fully positive row");
  const nodes=new Map(),rows=new Map();
  function add(p){
    const key=p.n.toString();
    if(nodes.has(key))return;
    nodes.set(key,p);
    if(!rows.has(p.lo.toString()))rows.set(p.lo.toString(),p);
  }
  for(let e=root.lo-root.d;e<root.lo;e++){
    for(let p of v.path(e))add(p);
  }
  const sorted=[...nodes.values()].sort((a,b)=>a.n<b.n?-1:a.n>b.n?1:0);
  const defs=[...rows.values()].sort((a,b)=>a.lo<b.lo?-1:a.lo>b.lo?1:0);
  const files={}, mods=[];
  const h=(imports)=>imports.map(x=>"import "+x+"\n").join("")+
    "namespace "+name+"\nopen H272Region H272BackwardBasin\n"+
    "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n";
  const tail="end "+name+"\n";
  function sdef(p){
    return "def s"+p.lo+" : ResetSummary := summary "+T+" "+p.lo+" "+p.hi+" "+p.d+"\n"+
      "theorem sw"+p.lo+" : s"+p.lo+".Sound := sweep_sound (w := "+rle(p.w)+") (by decide +kernel)\n";
  }
  // Each summary has its own proof. Group only distinct words, not all exit nodes.
  const owner=new Map();
  for(let i=0;i<defs.length;i+=shard){
    const mod=name+"Words"+(i/shard),group=defs.slice(i,i+shard);
    files[mod+".lean"]=h(["H272BackwardBasin"])+group.map(sdef).join("")+tail;
    mods.push(mod);
    for(let p of group)owner.set(p.lo.toString(),mod);
  }
  const wordMods=mods.slice();
  let prev=null, block=0;
  // Point nodes ordered by increasing deficit, so every dependency is earlier.
  for(let i=0;i<sorted.length;i+=shard){
    const mod=name+"Exits"+(block++),group=sorted.slice(i,i+shard);
    const imports=[...new Set(group.map(p=>owner.get(p.lo.toString())))];
    if(prev)imports.unshift(prev);else imports.unshift("H272BackwardBasin");
    let s=h(imports);
    if(!prev)s+="theorem g0 : Good "+T+" 0 := good_zero _\n";
    for(let p of group){
      s+="theorem g"+p.n+" : Good "+T+" "+p.n+" :=\n"+
        "  repeated_exit (lo := "+p.lo+") (hi := "+p.hi+") (d := "+p.d+") (q := "+p.q+") sw"+p.lo+
        " (by decide +kernel) g"+p.e+"\n";
    }
    files[mod+".lean"]=s+tail;
    mods.push(mod);prev=mod;
  }
  // The short exit window is combined as a balanced proof of an interval.
  function join(lo,hi){
    if(hi-lo===1n)return "(good_band_one g"+lo+")";
    const m=(lo+hi)/2n;
    return "(good_band_join "+join(lo,m)+" "+join(m,hi)+")";
  }
  const rootDef={lo:root.lo,hi:root.hi,d:root.d,w:root.w1+root.w2};
  let f=h([prev??"H272BackwardBasin"]);
  // This root may already be a dependency only if malformed (its exits are smaller).
  if(rows.has(root.lo.toString()))throw Error("root among its own predecessors");
  f+=sdef(rootDef);
  f+="theorem exit_window : GoodBand "+T+" "+(root.lo-root.d)+" "+root.lo+" :=\n  "+join(root.lo-root.d,root.lo)+"\n";
  f+="theorem certified_band : GoodBand "+T+" "+root.lo+" "+(root.hi+1n)+" :=\n"+
     "  row_good sw"+root.lo+" (by decide +kernel) (by decide +kernel) exit_window\n"+
     "#print axioms certified_band\n"+tail;
  files[name+".lean"]=f;mods.push(name);
  return {files,mods,stats:{target:T,lo:root.lo,hi:root.hi,d:root.d,length:root.hi-root.lo+1n,pointNodes:nodes.size,wordRows:rows.size+1,modules:mods.length}};
}
if(require.main===module){
  const out=process.argv[2]??".", row=Number(process.argv[3]??"5965"), rows=Number(process.argv[4]??"8000");
  const target=BigInt(process.argv[5]??"2166395068749415480946728244"),name=process.argv[6]??"H272Basin58M";
  const v=basin(target,10000000000n,rows), g=generate(v,row,name);
  fs.mkdirSync(out,{recursive:true});
  for(let [f,s] of Object.entries(g.files))fs.writeFileSync(path.join(out,f),s);
  console.log(JSON.stringify({stats:g.stats,modules:g.mods},(_,v)=>typeof v==="bigint"?v.toString():v,2));
}
module.exports={generate};
