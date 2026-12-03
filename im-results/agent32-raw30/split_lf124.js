const fs=require("fs"),dir=process.argv[2],base="Raw30ZeroRELF124",ns="BB6.Agent32Raw30ZeroRELF124";
const src=fs.readFileSync(dir+"/"+base+".lean","utf8");
const h=src.indexOf("theorem high_0 "),a=src.indexOf("def C (n m"),seed=src.indexOf("theorem seed0 "),f=src.indexOf("theorem first ");
if(!(0<h&&h<a&&a<seed&&seed<f))throw Error("bad split boundaries");
const write=(name,body)=>fs.writeFileSync(dir+"/"+name+".lean",body);
const pre=imports=>imports.map(n=>"import "+n).join("\n")+"\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace "+ns+"\nopen BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent31Pump.Auto BB6Coverage.Agent50Zipper\n";
const end="\nend "+ns+"\n";
write(base+"Core",src.slice(0,h)+end);
const blocks=s=>s.trim().split(/(?=^theorem )/m).filter(Boolean);
const chunks=[...blocks(src.slice(h,a)),...blocks(src.slice(seed,f))];
const count=6,groups=Array.from({length:count},()=>[]),raw=[];
for(const v of chunks){if(/^theorem (high|low[0-7])Raw\b/.test(v))raw.push(v);else groups[groups.reduce((b,g,i)=>g.length<groups[b].length?i:b,0)].push(v)}
for(let i=0;i<count;i++)write(base+"Part"+i,pre([base+"Core"])+groups[i].join("\n")+end);
write(base,pre(Array.from({length:count},(_,i)=>base+"Part"+i))+raw.join("\n")+"\n"+src.slice(a,seed)+src.slice(f));
console.log("split "+chunks.length+" declarations into "+count+" groups and "+raw.length+" rule compositions");
