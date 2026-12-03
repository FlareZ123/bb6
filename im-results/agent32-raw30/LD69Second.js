// Exact source generation for row69's four remaining D1/F first-query branches.
// Each generated theorem is an independent one-hole nonhalting cylinder.
// Discovery is not proof: the Lean source gate checks the literal table,
// symbolic affine paths and blank seed before any candidate is accepted.
const fs=require("fs"),path=require("path");
const dir=__dirname, lf=fs.readFileSync(path.join(dir,"LF91Sweep.js"),"utf8"),ld=fs.readFileSync(path.join(dir,"LDLateSweep.js"),"utf8");
const root=JSON.parse(fs.readFileSync(path.join(dir,"discovery-46865799811/1LD.json"),"utf8")).rows.find(r=>r.i===69);
if(root.table!=="1RB0LC1RC0LB0RD0RE1LB---1LD1RA------"||root.holes!==3)throw Error("wrong literal");
const T=root.table.match(/.../g),all=[];
for(let b of "01")for(let d of "LR")for(let q of "ABCDEF")all.push(b+d+q);
const discover=new Function("eq",ld.slice(ld.indexOf("function discover"),ld.indexOf("function classify"))+"\nreturn discover")((a,b)=>JSON.stringify(a)===JSON.stringify(b));
function engine(base){return new Function("base",lf.slice(lf.indexOf("const cases="),lf.indexOf("if(typeof require"))+"\nreturn {solve,step,makeModule};")(base)}
let result=[],receipts=[],idx=0;
const group=Number(process.argv[2]),out=process.argv[3];
if(!Number.isInteger(group)||group<0||group>7||!out)throw Error("usage: node LD69Second.js GROUP OUTDIR");
for(const d of ["0LF","1LF","0RF","1RF"])for(const f of all){
  if(idx++%8!==group)continue;
  const t=T.slice(),slot=d[1]==="L"?10:11;t[slot]=f;
  const e=engine(t),c=discover(t,d,e.step,20000),name="Raw30ZeroRELD69D"+d+"F"+f,ns="BB6.Agent32"+name;
  const full=t.slice();full[7]=d;
  const entry={d,f,table:full.join(""),...c};
  if(c.kind==="regular"){
    try{
      const sol=e.solve(c.spec);
      const proof=e.makeModule([sol]).replaceAll("BB6.Agent32Raw30ZeroRELF91Sweep",ns).replace("\nnamespace D"+d+"\n","\n").replace("\nend D"+d+"\n","\n");
      fs.writeFileSync(path.join(out,name+".lean"),proof);
      receipts.push(name+" "+ns+".never");
    }catch(err){entry.kind="unresolved";entry.reason=String(err)}
  }
  result.push(entry);
}
fs.writeFileSync(path.join(out,"modules.tsv"),receipts.join("\n")+"\n");
fs.writeFileSync(path.join(out,"discovery.json"),JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify({group,generated:receipts.length,queries:result.filter(r=>r.kind==="query").length,unresolved:result.filter(r=>!["regular","query"].includes(r.kind)).length}));
