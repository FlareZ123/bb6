// Exact original-source generator for the entire three-hole row69 cut.
// Manifest entries are untrusted: every block closure and first-query path is
// subsequently checked by the Lean kernel against the literal partial table.
const fs=require("fs"),path=require("path");
const dir=__dirname, M=JSON.parse(fs.readFileSync(path.join(dir,"ld69-block-manifest.json"),"utf8"));
const template=fs.readFileSync(path.join(dir,"Raw30ZeroRELF91Cover.lean"),"utf8");
const root="1RB0LC1RC0LB0RD0RE1LB---1LD1RA------", all=[];
for(const b of "01")for(const d of "LR")for(const q of "ABCDEF")all.push(b+d+q);
const subs=["0LF","1LF","0RF","1RF"], bound=3000;
if(M.parent!==root||JSON.stringify(M.first)!=="[1452,7]"||M.rows.length!==120)throw Error("wrong cut");
const rows=new Map(M.rows.map(r=>[r.d+r.c,r]));
if(rows.size!==120)throw Error("duplicate manifest row");
function child(t,i,c){let a=t.match(/.../g);if(a[i]!=="---")throw Error("not a hole");a[i]=c;return a.join("")}
function row(d,c){let r=rows.get(d+c);if(!r)throw Error("missing "+d+c);
  let t=child(root,7,d);if(c!=="---")t=child(t,d[1]==="L"?10:11,c);
  if(r.table!==t||Boolean(r.query)===Boolean(r.cert))throw Error("bad row "+d+c);
  return r;
}
for(const d of all){
  let r=row(d,"---");
  if(Boolean(r.query)!==subs.includes(d))throw Error("wrong first layer");
  if(r.query){if(r.query[0]!==1453||r.query[1]!== (d[1]==="L"?10:11))throw Error("wrong second slot");for(const c of all)row(d,c)}
}
function name(r){return "Raw30ZeroRELD69BlockD"+r.d+(r.c==="---"?"":"F"+r.c)}
function subName(d){return "Raw30ZeroRELD69D"+d+"BlockCover"}
const parentName="Raw30ZeroRELDLate69Cover", ns=n=>"BB6.Agent32"+n;
function move(a){return "⟨"+(a[0]==="1"?"true":"false")+","+(a[1]==="R"?"true":"false")+","+(a.charCodeAt(2)-65)+"⟩"}
function slot(i){return "("+(i>>1)+","+(i%2?"true":"false")+")"}
function tableLit(t){return "FAR.fromCodes ["+t.match(/.../g).map(a=>a==="---"?24:(a[0]==="1"?2:0)+(a[1]==="R"?1:0)+4*(a.charCodeAt(2)-65)).join(",")+"]"}
function step(c,t){let [q,L,R]=c,a=t[2*q+(L[0]==="1"?1:0)];if(a==="---")return null;
  let [b,d,s]=a,q2=s.charCodeAt(0)-65;
  return d==="R"?[q2,(R[0]||"0")+b+L.slice(1),R.slice(1)]:[q2,L.slice(1),b+R]}
function z(c){return "⟨"+c[0]+',w "'+c[1]+'",w "'+c[2]+'"⟩'}
function seed(lines,p,prefix,k,t,expectedSlot){
  let a=t.match(/.../g),c=[0,"",""],names=[];
  for(let j=0;j<k;){
    let begin=c,n=Math.min(80,k-j),name=prefix+"Step"+names.length;
    for(let h=0;h<n;h++){c=step(c,a);if(!c)throw Error("premature hole at "+p)}
    lines.push("theorem "+name+" : run0 "+p+" "+n+" "+z(begin)+" = some "+z(c)+" := rfl");
    names.push(name);j+=n;
  }
  if(step(c,a)!==null||2*c[0]+(c[1][0]==="1"?1:0)!==expectedSlot)throw Error("endpoint is not designated first query "+p);
  lines.push("theorem "+prefix+" : run0 "+p+" "+k+" ⟨0,[],[]⟩ = some "+z(c)+" := by","  exact "+names.reduce((a,b)=>"(join0 "+a+" "+b+")"));
}
function head(lines,n,t,first,other){
  lines.push("import SweepPumping","import SparseBlankDelay","import FARCheck","set_option maxRecDepth 100000","set_option maxHeartbeats 0","namespace "+ns(n),"open BB6Coverage BB6Coverage.Agent31Pump BB6.Agent13BlankDelay","open BB6Coverage.Agent50Zipper (zrun zrun_sound embed read_embed)","def w (s : String) : List Bool := s.toList.map (· == '1')","def parent : PartialMachine := "+tableLit(t),"theorem root : parent initialSlot = some (some ⟨true,true,1⟩) := rfl","theorem holeD : parent "+slot(first)+" = none := rfl");
  if(other!==null)lines.push("theorem holeF : parent "+slot(other)+" = none := rfl");
  let body=template.slice(template.indexOf("theorem reached"),template.indexOf(other===null?"theorem otherOrdinary":"theorem run0_mono")).replaceAll("1460",String(bound));
  if(other!==null)body=body.replaceAll("(3,true)","FIRST_SLOT").replaceAll("(5,true)",slot(other)).replaceAll("FIRST_SLOT",slot(first));
  lines.push(body);
}
function halt(lines,t,first,k){
  seed(lines,"parent","prefixRun",k,t,first);
  lines.push("theorem caseHalt (m : Machine) (hm : compatible parent m) (ht : m "+slot(first)+" = none) :","    WeightedBound "+bound+" m :=","  haltBound m hm "+k+" (by decide) "+slot(first)+" ht (reached parent m hm "+k+" _ prefixRun)");
}
function exactCase(lines,c,first,mod,kind){
  const mv=move(c), s=slot(first), n=ns(mod), endpoint=kind==="safe"?"parent":"table";
  lines.push("theorem eq"+c+" : refine parent "+s+" (some "+mv+") = "+n+"."+endpoint+" := by","  funext s","  rcases s with ⟨q,a⟩","  have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega","  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl","  all_goals cases a <;> rfl",
  "theorem case"+c+" (m : Machine) (hm : compatible parent m) (ht : m "+s+" = some "+mv+") :","    WeightedBound "+bound+" m := by","  have hc := (compatible_refine_iff parent m "+s+" holeD (some "+mv+")).mpr ⟨hm,ht⟩","  rw [eq"+c+"] at hc",kind==="safe"?"  exact "+n+".safe m hc":"  exact safeNever m ("+n+".never m hc)");
}
function lateCase(lines,r,c,first,other){
  let [k,s]=r.query, mv=move(c), firstSlot=slot(first);
  if(s!==other||k+6>bound)throw Error("not final bounded query");
  lines.push("def p"+c+" : PartialMachine := refine parent "+firstSlot+" (some "+mv+")");
  seed(lines,"p"+c,"late"+c,k,r.table,s);
  lines.push("theorem case"+c+" (m : Machine) (hm : compatible parent m) (ht : m "+firstSlot+" = some "+mv+") :","    WeightedBound "+bound+" m := by","  have hc : compatible p"+c+" m := (compatible_refine_iff parent m "+firstSlot+" holeD (some "+mv+")).mpr ⟨hm,ht⟩","  exact lateBound m hm "+mv+" ht "+k+" (by decide) (reached p"+c+" m hc "+k+" _ late"+c+")");
}
function finish(lines,n,first){
  lines.push("theorem safe (m : Machine) (hm : compatible parent m) : WeightedBound "+bound+" m := by","  cases ht : m "+slot(first)+" with","  | none => exact caseHalt m hm ht","  | some v =>","    rcases v with ⟨w,r,q⟩","    have hq : q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega","    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl","    all_goals cases w <;> cases r","    all_goals first",...all.map(c=>"      | exact case"+c+" m hm ht"),"theorem cover : Cover (WeightedBound "+bound+") parent := Cover.leaf parent safe","#print axioms safe","#print axioms cover","end "+ns(n));
  return lines.join("\n")+"\n";
}
const [group,out]=process.argv.slice(2);
if(!out||!(group==="root"||subs.includes(group)))throw Error("usage: node LD69BlockCover.js root|0LF|1LF|0RF|1RF OUTDIR");
const groupRows=group==="root"?all.map(d=>row(d,"---")):all.map(c=>row(group,c));
const blocks=groupRows.filter(r=>r.cert);
const blockLines=blocks.map(r=>[r.table,r.cert.w,r.cert.ld,r.cert.rd,name(r),r.cert.n].join(" "));
fs.writeFileSync(path.join(out,"blocks.tsv"),blockLines.join("\n")+"\n");
let lines=blocks.map(r=>"import "+name(r));
if(group==="root"){
  lines.push(...subs.map(d=>"import "+subName(d)));
  head(lines,parentName,root,7,null);halt(lines,root,7,1452);
  for(const d of all){let r=row(d,"---");exactCase(lines,d,7,r.cert?name(r):subName(d),r.cert?"never":"safe")}
  fs.writeFileSync(path.join(out,parentName+".lean"),finish(lines,parentName,7));
}else{
  const p=row(group,"---"),first=p.query[1],other=21-first,n=subName(group);
  head(lines,n,p.table,first,other);halt(lines,p.table,first,p.query[0]);
  for(const c of all){let r=row(group,c);if(r.cert)exactCase(lines,c,first,name(r),"never");else lateCase(lines,r,c,first,other)}
  fs.writeFileSync(path.join(out,n+".lean"),finish(lines,n,first));
}
