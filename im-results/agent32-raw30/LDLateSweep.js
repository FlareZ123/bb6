// Exact-source generation for the late D1 cut of Raw30/ZeroRE/1LD.
// The simulated affine samples are proposals only. The reused generators emit
// literal step, opaque-tail sweep, reframe, seed and infinite-growth Lean proofs.
const fs=require("fs"),path=require("path");
const directory=__dirname;
const rows=JSON.parse(fs.readFileSync(path.join(directory,"discovery-46865799811/1LD.json"),"utf8")).rows;
const lf=fs.readFileSync(path.join(directory,"LF91Sweep.js"),"utf8");
const multi=fs.readFileSync(path.join(directory,"LDPeriodicSweep.js"),"utf8");
const all=[]; for(const b of ["0","1"])for(const d of ["L","R"])for(const s of "ABCDEF")all.push(b+d+s);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function baseOf(i){const r=rows.find(x=>x.i===i);if(!r||![66,69,101,117,118,179].includes(i))throw Error("unsupported parent");const t=r.table.match(/.../g);if(t[7]!=="---")throw Error("expected D1 hole");return t}
function engine(base){return new Function("base",lf.slice(lf.indexOf("const cases="),lf.indexOf("if(typeof require"))+"\nreturn {solve,step,makeModule};")(base)}
function discover(base, code, step, limit=45000) {
  const t=base.slice(); t[7]=code;
  let c=[0,"",""], visits=new Map();
  for(let k=0;k<limit;k++){
    const [q,L,R]=c;
    if(q===3 && /^1(0111)+$/.test(L) && R.length<=40){
      const n=(L.length-1)/4, a=visits.get(R)||[];
      if(a.length>=2){
        const x=a[a.length-2],y=a[a.length-1],inc=y.n-x.n;
        if(inc>=0&&n-y.n===inc){
          const cost=y.k-x.k,cost2=k-y.k;
          const A=inc===0?(cost===cost2?0:-1):(cost2-cost)/inc;
          if(Number.isInteger(A)&&A>=0){
            for(let N=1;N<=Math.min(x.n,5);N++){
              const B=cost-A*(x.n-N);if(B<=0)continue;
              let ok=true; for(let j=0;j<2;j++){
                let v=[3,"1"+"0111".repeat(N+j),R];
                for(let z=0;z<B+A*j;z++){v=step(v,t);if(!v){ok=false;break}}
                if(!ok||!eq(v,[3,"1"+"0111".repeat(N+j+inc),R])){ok=false;break}
              }
              if(ok)return {kind:"regular",spec:[code,N,R,inc,A,B,x.k,x.n]};
            }
          }
        }
      }
      a.push({n,k});visits.set(R,a)
    }
    const next=step(c,t);if(!next)return {kind:"query",k,slot:q*2+(L[0]==="1"?1:0),c};c=next;
  }
  return {kind:"unknown"};
}
function classify(i,base,code,step){
  const t=base.slice();t[7]=code;
  if(i===66){
    const late={"0LF":636,"0RF":633,"1RA":634,"1RF":633};
    if(Object.hasOwn(late,code)){
      let c=[0,"",""];
      for(let k=0;k<late[code];k++){c=step(c,t);if(!c)throw Error("premature row66 hole "+code);}
      const slot=c[0]*2+(c[1][0]==="1"?1:0);
      if(slot!==11||step(c,t)!==null)throw Error("row66 first-query mismatch "+code);
      return {kind:"query",k:late[code],slot,c};
    }
    return {kind:"block"};
  }
  if(code==="0RD")return {kind:"multi",spec:{table:t.join(""),start:[3,["10","01","00111011101110111011101110111011101110111011101110111"],[""]],A:0,B:10,seed:i===117?1878:1940}};
  if(code==="1LE"&&i===118)return {kind:"universal"};
  if(code==="1LE"&&i!==118)return {kind:"multi",spec:{table:t.join(""),start:[3,["1"+"0111".repeat(11),"0111",""],["1011","0111","00111"]],A:64,B:i===117?804:832,seed:i===117?2146:2228}};
  return discover(base,code,step);
}
function name(i,code){return "Raw30ZeroRELDLate"+i+"D"+code}
function ns(i,code){return "BB6.Agent32"+name(i,code)}
function generate(i,group,out){
  const base=baseOf(i),e=engine(base);
  const receipts=[];
  for(const [j,code] of all.entries()){
    if(j%5!==group)continue;
    const c=classify(i,base,code,e.step);
    console.log(JSON.stringify({i,code,...c}));
    if(c.kind==="unknown"&&i!==118)throw Error("unclassified "+i+" "+code);
    if(c.kind!=="regular"&&c.kind!=="multi"&&c.kind!=="universal")continue;
    const n=name(i,code);let proof;
    if(c.kind==="universal")proof=fs.readFileSync(path.join(directory,n+".lean"),"utf8");
    else if(c.kind==="regular"){
      const result=e.solve(c.spec);
      proof=e.makeModule([result]).replaceAll("BB6.Agent32Raw30ZeroRELF91Sweep",ns(i,code)).replace("\nnamespace D"+code+"\n","\n").replace("\nend D"+code+"\n","\n");
    }else{
      const id="Late"+i+"D"+code;
      const f=new Function("specs",multi.slice(multi.indexOf("function generate"),multi.indexOf("if(typeof require"))+"\nreturn generate")({[id]:c.spec});
      proof=f(id);
    }
    fs.writeFileSync(path.join(out,n+".lean"),proof);
    receipts.push(n+" "+ns(i,code)+".never");
  }
  fs.writeFileSync(path.join(out,"modules.tsv"),receipts.join("\n")+"\n");
}
function tableLit(t){const codes=t.map(a=>a==="---"?24:((a[0]==="1"?2:0)+(a[1]==="R"?1:0)+4*(a.charCodeAt(2)-65)));return "FAR.fromCodes ["+codes.join(",")+"]"}
function move(a){return "⟨"+(a[0]==="1"?"true":"false")+","+(a[1]==="R"?"true":"false")+","+(a.charCodeAt(2)-65)+"⟩"}
function slot(s){return "("+(s>>1)+","+(s%2===1?"true":"false")+")"}
function z(c){return "⟨"+c[0]+',w "'+c[1]+'",w "'+c[2]+'"⟩'}
function seed(lines,p,prefix,k,t,step){
  let c=[0,"",""],names=[];
  for(let j=0;j<k;){let begin=c,n=Math.min(80,k-j),name=prefix+"Step"+names.length;for(let h=0;h<n;h++){c=step(c,t);if(!c)throw Error("premature hole")};lines.push("theorem "+name+" : run0 "+p+" "+n+" "+z(begin)+" = some "+z(c)+" := rfl");names.push(name);j+=n}
  lines.push("theorem "+prefix+" : run0 "+p+" "+k+" ⟨0,[],[]⟩ = some "+z(c)+" := by","  exact "+names.reduce((a,b)=>"(join0 "+a+" "+b+")"));
  return c;
}
function cover(i,out){
  const base=baseOf(i),e=engine(base),r=rows.find(x=>x.i===i),hole=base.findIndex((a,j)=>a==="---"&&j!==7);
  if(r.holes!==2)throw Error("only exactly two holes in cover generator");
  const results=all.map(code=>({code,...classify(i,base,code,e.step)}));
  if(results.some(a=>a.kind==="unknown"))throw Error("unclassified child; cannot make cover");
  const limit=i===66?650:2000;
  let lines=results.filter(a=>a.kind!=="query").map(a=>"import "+name(i,a.code));
  if(i===66)lines.push("import SweepPumping");
  lines.push("import SparseBlankDelay","import FARCheck","set_option maxRecDepth 100000","set_option maxHeartbeats 0","","namespace BB6.Agent32Raw30ZeroRELDLate"+i+"Cover","open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay","open BB6Coverage.Agent50Zipper (zrun zrun_sound embed read_embed)","def w (s : String) : List Bool := s.toList.map (· == '1')","def parent : PartialMachine := "+tableLit(base),"theorem root : parent initialSlot = some (some ⟨true,true,1⟩) := rfl","theorem holeD : parent (3,true) = none := rfl","theorem holeF : parent "+slot(hole)+" = none := rfl");
  // Use the accepted LF91 compatibility/weighted transport, with the exact remaining slot substituted.
  const template=fs.readFileSync(path.join(directory,"Raw30ZeroRELF91Cover.lean"),"utf8");
  lines.push(template.slice(template.indexOf("theorem reached"),template.indexOf("theorem run0_mono")).replaceAll("1460",String(limit)).replaceAll("(5,true)",slot(hole)));
  const at=seed(lines,"parent","prefixRun",r.query,base,e.step);
  if(at[0]!==3||at[1][0]!=="1"||e.step(at,base)!==null)throw Error("invalid D1 seed");
  lines.push("theorem caseHalt (m : Machine) (hm : compatible parent m) (ht : m (3,true) = none) :","    WeightedBound "+limit+" m :=","  haltBound m hm "+r.query+" (by decide) (3,true) ht (reached parent m hm "+r.query+" _ prefixRun)");
  for(const a of results){
    const c=a.code,t=base.slice();t[7]=c;const mv=move(c);
    if(a.kind==="query"){
      if(a.slot!==hole||a.k+6>limit)throw Error("late query not within bound");
      lines.push("def p"+c+" : PartialMachine := refine parent (3,true) (some "+mv+")");
      const at=seed(lines,"p"+c,"late"+c,a.k,t,e.step);
      if(!eq(at,a.c)||e.step(at,t)!==null)throw Error("bad query");
      lines.push("theorem case"+c+" (m : Machine) (hm : compatible parent m) (ht : m (3,true) = some "+mv+") :","    WeightedBound "+limit+" m := by","  have hc : compatible p"+c+" m := (compatible_refine_iff parent m (3,true) holeD (some "+mv+")).mpr ⟨hm,ht⟩","  exact lateBound m hm "+mv+" ht "+a.k+" (by decide) (reached p"+c+" m hc "+a.k+" _ late"+c+")");
    }else{
      const n=ns(i,c);
      lines.push("theorem eq"+c+" : refine parent (3,true) (some "+mv+") = "+n+".table := by","  funext s","  rcases s with ⟨q,a⟩","  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega","  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl","  all_goals cases a <;> rfl","theorem case"+c+" (m : Machine) (hm : compatible parent m) (ht : m (3,true) = some "+mv+") :","    WeightedBound "+limit+" m := by","  have hc := (compatible_refine_iff parent m (3,true) holeD (some "+mv+")).mpr ⟨hm,ht⟩","  rw [eq"+c+"] at hc","  exact safeNever m ("+n+".never m hc)");
    }
  }
  lines.push("theorem safe (m : Machine) (hm : compatible parent m) : WeightedBound "+limit+" m := by","  cases ht : m (3,true) with","  | none => exact caseHalt m hm ht","  | some v =>","    rcases v with ⟨w,r,q⟩","    have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega","    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl","    all_goals cases w <;> cases r","    all_goals first",...all.map(c=>"      | exact case"+c+" m hm ht"),"theorem cover : Cover (WeightedBound "+limit+") parent := Cover.leaf parent safe","#print axioms safe","#print axioms cover","end BB6.Agent32Raw30ZeroRELDLate"+i+"Cover");
  fs.writeFileSync(out,lines.join("\n")+"\n");
}
const [mode,row,arg,out]=process.argv.slice(2);
if(mode==="group")generate(Number(row),Number(arg),out);
else if(mode==="cover")cover(Number(row),arg);
else throw Error("usage: LDLateSweep.js group ROW GROUP DIR | cover ROW OUT.lean");
