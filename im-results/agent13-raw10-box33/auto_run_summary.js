// Untrusted automatic discovery for exact or partial residual tables.
// The only accepted result is the independently kernel-checked Lean witness.
const fs=require("fs"),path=require("path");
const {discover,discoverBlock,compress}=require("./run_summary_search.js");
const {emit}=require("./emit_run_summary.js");
const [input,output,family]=process.argv.slice(2);
if(!/^[A-Za-z][A-Za-z0-9]*$/.test(family))throw Error("invalid Lean module stem");
const machines=JSON.parse(fs.readFileSync(input,"utf8"));
const extended=["Box33D18V12","Box33D18V23","Box33D18V22","Box33D18V3","BB6PaperCryptids"].includes(family);
const cap=extended?50000:25000;
const symmetricBase=[[2,3,1,0],[3,3,1,0],[3,3,3,3],[4,3,1,0],[3,4,1,0],[4,4,1,0],[3,3,1,1],[3,3,1,2],[3,3,1,3],[4,3,1,2],[5,5,3,1,1,0],[4,5,3,1,1,0],[5,4,3,1,1,0],[4,4,2,1,1,0],[4,3,4,1,1,0],[5,4,4,1,1,0]];
const symmetricExtra=[[5,4,2,0],[6,4,2,0],[6,5,2,0],[7,5,2,0],[6,6,2,0],[7,6,2,0],[5,5,3,1,1,0],[6,5,3,1,1,0],[6,6,3,1,1,0],[7,5,3,1,1,0],[7,6,3,1,1,0],[5,4,4,1,1,0],[6,4,4,1,1,0],[6,5,4,1,1,0]];
const asymmetricBase=[
 [[2,3,1,0],[4,5,3,1,1,0]],[[3,3,1,0],[5,5,3,1,1,0]],
 [[5,5,3,1,1,0],[2,3,1,0]],[[3,3,3,3],[3,3,1,0]],
 [[3,3,1,0],[3,3,3,3]],[[4,3,1,2],[3,3,1,0]],
 [[3,3,1,0],[4,3,1,2]],[[3,3,3,3],[3,3,3,3]]
];
const asymmetricExtra=[
 [[4,4,2,0],[5,5,3,1,1,0]],[[5,5,3,1,1,0],[4,4,2,0]],
 [[6,5,3,1,1,0],[3,3,1,0]],[[3,3,1,0],[6,5,3,1,1,0]],
 [[6,6,3,1,1,0],[4,4,2,0]],[[4,4,2,0],[6,6,3,1,1,0]]
];
const symmetric=extended?[...symmetricBase,...symmetricExtra]:symmetricBase;
const asymmetric=extended?[...asymmetricBase,...asymmetricExtra]:asymmetricBase;
const params=[...symmetric.map(x=>[x,x]),...asymmetric];
const blocks=[];
for(let w=2;w<=(extended?9:7);w++)
 for(let k of (extended?[1,2,3,4]:[1,2,3]))
  for(let c of (extended?[1,2,3,4]:[1,2,3]))
   for(let p of (extended?[1,2]:[1]))blocks.push([w,k,c,p]);
fs.mkdirSync(output,{recursive:true});
// Replay locally discovered exact block parameters, not the failed search space.
const bankPath=path.join(__dirname,"d18-candidate-parameters.json");
const match=family.match(/^Box33D18V(\d+)$/);
const bank=match&&fs.existsSync(bankPath)?JSON.parse(fs.readFileSync(bankPath,"utf8"))[match[1]]:null;
const saved=new Map(bank?bank.found.map(([t,n,p])=>[t.join(","),{n,p}]):[]);
const failed=new Set(bank?bank.missing.map(t=>t.join(",")):[]);
const found=[],missing=[];
for(let i=0;i<machines.length;i++){
 const m=machines[i];let cert=null,used=null;
 const key=m.join(",");
 if(saved.has(key)){
  const {n,p}=saved.get(key);
  const raw=discoverBlock(m,p,p,50000);
  if(!raw)throw Error("saved block witness did not reproduce: "+key);
  cert=compress(m,raw.L,raw.R);used={block:[p,p]};
  if(cert.count!==n)throw Error("saved witness size mismatch: "+key);
 }else if(failed.has(key)&&process.env.BOX33_RETRY_UNRESOLVED!=="1"){
  missing.push(m);continue;
 }
 if(!cert)for(const [l,r] of params){let raw=discover(m,l,r,cap);if(raw){cert=compress(m,raw.L,raw.R);used=[l,r];break}}
 if(!cert){for(const p of blocks){let raw=discoverBlock(m,p,p,cap);if(raw){cert=compress(m,raw.L,raw.R);used={block:[p,p]};break}}}
 if(!cert){missing.push(m);continue}
 const mod=family+"AutoRun"+i, entry={machine:m,L:cert.L,R:cert.R,count:cert.count,params:used,history:cert.history};
 fs.writeFileSync(path.join(output,mod+".lean"),emit({0:entry},mod));
 fs.writeFileSync(path.join(output,mod+".json"),JSON.stringify(entry)+"\n");
 found.push({table:m,module:mod,namespace:"BB6.Agent13."+mod+".M0",count:cert.count});
}
const result={found,missing};fs.writeFileSync(path.join(output,"auto-run-manifest.json"),JSON.stringify(result,null,2)+"\n");
console.log("run-summary fallback: "+found.length+" closed / "+missing.length+" unresolved (candidate, kernel check required)");
