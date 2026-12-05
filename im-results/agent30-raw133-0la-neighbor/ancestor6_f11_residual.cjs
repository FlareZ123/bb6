/* Search only the 41 uncovered F11 literals, never the existing 62k cut leaves.
   The output is untrusted discovery data; the resulting descriptor must be
   replayed and checked in Lean. */
const d=require("./discover.cjs"),e=require("./ancestor5.cjs"),fs=require("node:fs");
const list=(process.argv[4] ? JSON.parse(fs.readFileSync(process.argv[4],"utf8")) : require("./ancestor6-recipes/f11/discovery-summary.json")).residual;
const i=Number(process.argv[2]);
if(!Number.isInteger(i)||i<0||i>=list.length)throw Error("bad residual index "+i);
const t=list[i],p=d.parse(t),limit=24000;
const out={i,t,result:["unknown"]};
const check=(spec,desc)=>{let c=d.learn(p,desc,limit);if(c){out.result=["far",spec,limit];out.states=c.seen.length;return true}return false};
const v=d.scan(p,100000);
if(v[0]!=="open")out.result=["scan",100000,v];
else {
 let done=false;
 for(const spec of d.extraSpecs().slice(0,200)){if(check(spec,d.blockRle(...spec.slice(1)))){done=true;break}}
 if(!done)for(const spec of e.phaseSpecs()){if(check(spec,e.phaseBlocks(...spec.slice(1)))){done=true;break}}
 if(!done)for(let lag=1;lag<=4&&!done;lag++)for(let n=1;n<=4&&!done;n++)for(let cap=1;cap<=3&&!done;cap++)for(let mod=1;mod<=3&&!done;mod++){let spec=["xorRle",lag,n,cap,mod];done=check(spec,e.xorRle(d,lag,n,cap,mod))}
}
fs.writeFileSync(process.argv[3],JSON.stringify(out,null,2)+"\n");
console.log("EXACT SIBLING RESIDUAL",JSON.stringify(out));
