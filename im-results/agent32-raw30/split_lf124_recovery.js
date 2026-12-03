// After original split_lf124.js, selectively replace one slow part by
// import-only wrapper and independent smaller theorem modules.
// Usage: node split_lf124_recovery.js DIR GROUP [MAX_DECLS=4]
// Compile Sub*.lean first, then original PartGROUP.lean, then join.
// Keep other Part*.olean files from exact same source/core.
const fs=require("fs"),dir=process.argv[2],g=process.argv[3],size=Number(process.argv[4]||4);
if(!dir||!["1","2"].includes(g)||!Number.isInteger(size)||size<1)throw Error("usage: DIR GROUP(1|2) [MAX_DECLS]");
const base="Raw30ZeroRELF124Part"+g, file=dir+"/"+base+".lean",src=fs.readFileSync(file,"utf8");
const first=src.indexOf("\ntheorem "),end=src.lastIndexOf("\nend BB6.Agent32Raw30ZeroRELF124");
if(first<0||end<=first)throw Error("unexpected original part structure");
const header=src.slice(0,first),footer=src.slice(end);
const ds=src.slice(first+1,end).split(/(?=^theorem )/m).filter(x=>x.trim());
if(ds.some(x=>!x.startsWith("theorem ")))throw Error("unexpected declaration");
const names=[];
for(let i=0;i<ds.length;i+=size){
  const name=base+"Sub"+names.length;
  fs.writeFileSync(dir+"/"+name+".lean",header+"\n"+ds.slice(i,i+size).join("\n")+footer);
  names.push(name);
}
fs.writeFileSync(file,names.map(x=>"import "+x).join("\n")+"\n");
console.log(names.join("\n"));
