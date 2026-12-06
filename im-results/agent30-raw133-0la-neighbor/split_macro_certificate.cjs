/* Break only the concrete kernel work into small source modules. */
const fs=require("fs");
function split(s,p,ns,dir){
 const start=s.indexOf("theorem tree_checked"),rules=s.indexOf("theorem local_rules_checked"),after=s.indexOf("theorem blank_checked");
 if(start<0||rules<0||after<0)throw Error("unexpected generated root");
 const open=s.slice(s.indexOf("namespace "+ns),s.indexOf("def parent"));
 const data=s.slice(0,start)+"end "+ns+"\n";
 fs.writeFileSync(dir+"/"+p+"Data.lean",data);
 const leafLine=s.match(/def tree : Tree := ([^\n]*)/)[1];
 const leaves=[...leafLine.matchAll(/\(\.leaf (⟨[^⟩]+⟩)\)/g)].map(x=>x[1]);
 if(leaves.length!==82)throw Error("unexpected tree leaves "+leaves.length);
 const h0=s.slice(start,rules);
 // Each of the other concrete checks is kept in its own module.
 const parts=[
  ["Tree",h0.slice(0,h0.indexOf("theorem zero_checked"))],
  ["Pad",h0.slice(h0.indexOf("theorem zero_checked"),h0.indexOf("theorem rows_checked"))],
  ["Rows",h0.slice(h0.indexOf("theorem rows_checked"),h0.indexOf("theorem prefixes_checked"))],
  ["Prefix",h0.slice(h0.indexOf("theorem prefixes_checked"))]
 ];
 const header="import "+p+"Data\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"+open;
 for(const [suffix,body] of parts){
  let h=header;
  if(suffix==="Rows")h="import "+p+"Pad\n"+h;
  fs.writeFileSync(dir+"/"+p+suffix+".lean",h+body+"end "+ns+"\n");
 }
 const chunks=[];
 for(let i=0;i<leaves.length;i+=4){
  const k=chunks.length,name="chunk"+k,mod=p+"Chunk"+k;
  chunks.push({name,mod});
  const body="def "+name+" : List Macro := ["+leaves.slice(i,i+4).join(",")+"]\n"+
   "theorem "+name+"_checked : "+name+".all (fun m => prefixStates.all (BB6.CorrelatedBlank.macroAt dfa certificate m)) = true := by decide +kernel\n";
  fs.writeFileSync(dir+"/"+mod+".lean",header+body+"end "+ns+"\n");
 }
 const imports=[...parts.map(([suffix])=>"import "+p+suffix),...chunks.map(c=>"import "+c.mod)].join("\n")+"\n";
 const join="theorem leaves_exact : tree.leaves = "+chunks.map(c=>c.name).join(" ++ ")+" := by rfl\n"+
 "theorem local_rules_checked : tree.leaves.all (fun m => prefixStates.all (BB6.CorrelatedBlank.macroAt dfa certificate m)) = true := by\n"+
 "  rw [leaves_exact]\n  simp only [List.all_append,"+chunks.map(c=>c.name+"_checked").join(",")+",Bool.and_self]\n"+
 s.slice(s.indexOf("theorem rules_checked"),after);
 fs.writeFileSync(dir+"/"+p+".lean",imports+"set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"+open+join+s.slice(after));
}
module.exports={split};
