#!/usr/bin/env node
"use strict";
/*
 * Turn discover_crossing_return.js output into source-level Lean candidates.
 * Usage: node emit_crossing_return_lean.js candidate.json ModuleName output-dir
 * The generated theorem has the same interface as the existing exact-table
 * replay: ModuleName.compatible_never .m. No numerical simulation is trusted.
 * The small M2 files supply the generic proof boilerplate; all machine,
 * history, graph, automaton, certificate, root, and entry data are replaced.
 */
const fs=require("fs"),path=require("path");
const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const moduleName=process.argv[3],outDir=process.argv[4];
if(!/^[A-Za-z][A-Za-z0-9_]*$/.test(moduleName)||!outDir)throw Error("invalid module/output");
const langName=moduleName+"Language";
const {options:opt,crossings:S,fixedBoundaryIDs:F,seed,edges:E,start,D,product:cert}=input;
const {table:T,entry,prefix,state,leftDepth}=opt;
const pad=opt.padding??8;
if(T.length!==12||T.some(x=>!Number.isInteger(x)||x<0||x>24))throw Error("invalid source table");
if(!/^[01]+$/.test(prefix)||!/^[01]*$/.test(seed)||!Number.isInteger(state)||state<0||state>5||!Number.isInteger(leftDepth)||leftDepth<0||!Number.isInteger(entry)||entry<0)throw Error("invalid root");
if(S.length<2||S[0].length!==0||F.length!==leftDepth+prefix.length+1||F[0]!==0||F[F.length-1]!==start)throw Error("invalid boundary data");
if(!Number.isInteger(pad)||pad<0||pad>1000)throw Error("invalid padding");
for(let s of S)if(s.length%2||s.some(z=>!Number.isInteger(z)||z<0||z>11)||s.some((z,i)=>i%2===0?((z>=6)===(s[i+1]>=6)):false))throw Error("unbalanced crossing history");
const Q=q=>"."+"ABCDEF"[q],B=b=>b?"true":"false",R=q=>q+6,L=q=>q;
const bits=w=>"["+Array.from(w,c=>B(Number(c))).join(",")+"]";
function pairs(id){let s=S[id],p=[];for(let i=0;i<s.length;i+=2)p.push([s[i]%6,s[i+1]%6]);return p;}
function pairList(id){return "["+pairs(id).map(([a,b])=>"("+Q(a)+","+Q(b)+")").join(",")+"]";}
function schedule(l,r,bit,kind){
  let p=0,j=0,a=bit,q=state,seq=[],all=[];
  function read(d){let z=d?r[j++]:l[p++];if(z===undefined)throw Error("missing arrival");if(d?z>=6:z<6)throw Error("wrong arrival direction");return d?z:z-6;}
  if(kind!==0){
    if(kind<0&&!r.length||kind>0&&!l.length){if(l.length||r.length)throw Error("unentered cell has crossings");return {all:[],bit};}
    q=read(kind<0?1:0);
  }
  for(let k=0;k<l.length+r.length+2;k++){
    if(kind===0&&p===l.length&&j===r.length){if(q!==state||a!==bit)throw Error("root does not restore");return {all:[seq],bit:a};}
    let z=T[2*q+a]-1;if(z<0)throw Error("halt in local schedule");
    let d=z&1,b=z>>1&1,q1=z>>2;
    seq.push({q,a,d,b,q1});
    if((d?r[j++]:l[p++])!==(d?R(q1):L(q1)))throw Error("departure mismatch");
    if(kind!==0&&d===(kind<0?1:0)){
      all.push(seq);seq=[];
      if(p===l.length&&j===r.length)return {all,bit:b};
    }
    a=b;q=read(d);
  }
  throw Error("incomplete local schedule");
}
function unchain(kind,child,h="h",w="w",z="z",pref=""){
  let out="  change "+kind+" x "+pairList(child)+" "+w+" "+z+" at "+h+"\n",n=pairs(child).length;
  for(let i=1;i<=n;i++)out+="  rcases "+h+" with ⟨"+pref+"s"+i+","+pref+"n"+i+","+pref+"p"+i+","+pref+"e"+i+","+h+"⟩\n";
  out+="  change "+(n?pref+"s"+n:w)+" = "+z+" at "+h+"\n  subst "+z+"\n";return out;
}
const sum=terms=>terms.reduceRight((a,b)=>b+"+("+a+")");
function localProof(name,kind,parent,child,b,c){
  const isR=kind==="RChain",sch=isR?schedule(S[parent],S[child],b,1):schedule(S[child],S[parent],b,-1);
  if(sch.bit!==c)throw Error("output bit mismatch "+name);
  let out="theorem "+name+" (x : V) (w z : Stream) (h : "+kind+" x (pairs "+child+") w z) :\n"+
    "    "+kind+" x (pairs "+parent+") (push "+B(b)+" w) (push "+B(c)+" z) := by\n";
  out+=unchain(kind,child);
  let s=0,cur="w",args=[],proofs=[];
  for(let seq of sch.all){
    let terms=[],stmts=[];
    for(let a of seq){
      if(a.d===(isR?1:0)){
        let ctx="(push "+B(a.b)+" l)",dst=isR?"atR "+Q(a.q1)+" "+ctx+" "+cur:"atL "+Q(a.q1)+" "+cur+" "+ctx;
        terms.push("1");stmts.push("(b := "+dst+") (by cases x <;> rfl)");
        s++;cur="s"+s;
        let [u,v]=pairs(child)[s-1];if(u!==a.q1)throw Error("child entry mismatch");
        let dest=isR?"⟨"+Q(v)+",l,"+B(a.b)+","+cur+"⟩":"⟨"+Q(v)+","+cur+","+B(a.b)+",l⟩";
        terms.push("n"+s);stmts.push("(b := "+dest+") (e"+s+" "+ctx+")");
      }else{terms.push("1");stmts.push("(by cases x <;> rfl)");}
    }
    args.push("push "+B(seq.at(-1).b)+" "+cur,sum(terms),"by omega","?_");
    let expr=stmts.at(-1);
    for(let i=stmts.length-2;i>=0;i--)expr="(join x "+stmts[i]+" "+expr+")";
    proofs.push("  · intro l\n    exact "+expr+"\n");
  }
  if(s!==pairs(child).length||sch.all.length!==pairs(parent).length)throw Error("unused excursions");
  out+="  change "+kind+" x "+pairList(parent)+" (push "+B(b)+" w) (push "+B(c)+" "+cur+")\n";
  out+=args.length?"  refine ⟨"+args.join(", ")+", rfl⟩\n"+proofs.join(""):"  rfl\n";
  return out+"\n";
}
function rootUn(kind,id,h,w,z,p){
  let out="  change "+kind+" x "+pairList(id)+" "+w+" "+z+" at "+h+"\n",n=pairs(id).length;
  if(!n){if(w!==z)throw Error("empty nontrivial root stream chain");return out;}
  for(let i=1;i<=n;i++)out+="  rcases "+h+" with ⟨"+p+"s"+i+","+p+"n"+i+","+p+"p"+i+","+p+"e"+i+","+h+"⟩\n";
  return out+"  change "+p+"s"+n+" = "+z+" at "+h+"\n  subst "+p+"s"+n+"\n";
}
function readTemplate(file){return fs.readFileSync(path.join(__dirname,file),"utf8");}
let lang=readTemplate("Box33D18V22M2Language.lean");
let ts="def tstep : Nat → Bool → List (Nat × Bool)\n";
for(let l=0;l<S.length;l++)for(let b=0;b<2;b++){
  let es=E.filter(e=>e[0]===l&&e[2]===b);
  if(es.length)ts+="  | "+l+", "+B(b)+" => ["+es.map(e=>"("+e[1]+","+B(e[3])+")").join(",")+"]\n";
}
ts+="  | _, _ => []\n\n";
lang=lang.slice(0,lang.indexOf("def tstep "))+ts+lang.slice(lang.indexOf("inductive Path"));
lang=lang.replace(/def table : List \(Nat × Nat\) := \[[^\n]*\]/,"def table : List (Nat × Nat) := ["+D.T.map(x=>"("+x.join(",")+")").join(",")+"]")
  .replace(/def accepts : List Nat := \[[^\n]*\]/,"def accepts : List Nat := ["+D.A.flatMap((a,i)=>a?[i]:[]).join(",")+"]")
  .replace("List.replicate 8 false","List.replicate "+pad+" false");
let cc="def cert : List PState := [\n"+cert.map(([q,s])=>"  ("+q+",["+s.map(x=>"("+x.join(",")+")").join(",")+"])").join(",\n")+"\n]\n";
lang=lang.slice(0,lang.indexOf("def cert "))+cc+lang.slice(lang.indexOf("def acceptPair"));
lang=lang.replaceAll("[(6,0)]","[("+start+",0)]").replaceAll("Path 6 0","Path "+start+" 0")
  .replace("theorem seed_good : good []","theorem seed_good : good "+bits(seed))
  .replaceAll("Box33D18V22M2Language",langName);
let template=readTemplate("Box33D18V22M2.lean");
let src=template.slice(0,template.indexOf("def step ")).replaceAll("Box33D18V22M2Language",langName).replaceAll("Box33D18V22M2",moduleName).replace(".m2",".m").replace("where | m2","where | m");
src+="def step (v : V) (c : Config) : Option Config :=\n  match v,c.q,c.a with\n";
for(let q=0;q<6;q++)for(let a=0;a<2;a++){
  let z=T[2*q+a]-1;
  src+="  | .m,"+Q(q)+","+B(a)+" => "+(z<0?"none":"some ("+(z&1?"right":"left")+" "+Q(z>>2)+" "+B(z>>1&1)+" c)")+"\n";
}
src+="\n"+template.slice(template.indexOf("def run "),template.indexOf("def pairs :")).replaceAll("Box33D18V22M2Language",langName);
src+="def pairs : Nat → List (Q × Q)\n";
for(let i=0;i<S.length;i++)src+="  | "+i+" => "+pairList(i)+"\n";
src+="  | _ => []\n\n";
for(let [l,r,b,c] of E){
  if(l===0&&(r!==0||b!==c))throw Error("invalid empty history edge");
  if(l!==0)src+=localProof("edge_"+l+"_"+r+"_"+b,"RChain",l,r,b,c);
}
for(let i=0;i<leftDepth;i++)src+=localProof("edge_left"+i,"LChain",F[i+1],F[i],0,0);
src+="theorem edge_sound (x : V) (t u : Nat) (b c : Bool) (w z : Stream)\n"+
  "    (he : (u,c) ∈ "+langName+".tstep t b)\n"+
  "    (h : RChain x (pairs u) w z) :\n"+
  "    RChain x (pairs t) (push b w) (push c z) := by\n"+
  "  have ht : t < "+S.length+" := by\n"+
  "    by_cases hn : t < "+S.length+"\n"+
  "    · exact hn\n"+
  "    · have hlarge : t = (t-"+S.length+")+"+S.length+" := by omega\n"+
  "      rw [hlarge] at he\n"+
  "      cases b <;> simp ["+langName+".tstep] at he\n"+
  "  have hts : "+Array.from({length:S.length},(_,i)=>"t="+i).join(" ∨ ")+" := by omega\n"+
  "  rcases hts with "+Array.from({length:S.length},()=>"rfl").join("|")+" <;> cases b <;>\n"+
  "    simp ["+langName+".tstep] at he\n";
for(let l=0;l<S.length;l++)for(let b=0;b<2;b++){
  let es=E.filter(e=>e[0]===l&&e[2]===b);if(!es.length)continue;
  if(es.length===1){
    let r=es[0][1];src+="  · rcases he with ⟨rfl,rfl⟩\n    "+(l===0?"change w = z at h; subst z; rfl":"exact edge_"+l+"_"+r+"_"+b+" x w z h")+"\n";
  }else{
    src+="  · rcases he with "+es.map(()=>"⟨rfl,rfl⟩").join("|")+"\n";
    for(let e of es)src+="    · exact edge_"+l+"_"+e[1]+"_"+b+" x w z h\n";
  }
}
src+="\n"+template.slice(template.indexOf("theorem path_sound "),template.indexOf("def root "));
const left="("+Array.from({length:leftDepth},()=>"push false (").join("")+"zeros"+")".repeat(leftDepth)+")";
const right=w=>"(pre "+bits(prefix.slice(1))+" (bits "+w+"))";
src+="def root (w : List Bool) : Config :=\n  ⟨"+Q(state)+","+left+","+B(Number(prefix[0]))+","+right("w")+"⟩\n\n";
src+="theorem root_run (x : V) (w z : List Bool)\n"+
  "    (h : RChain x (pairs "+start+") (bits w) (bits z)) :\n"+
  "    ∃ n, 0 < n ∧ run x n (root w) = some (root z) := by\n";
for(let i=prefix.length-1;i>=1;i--){
  let l=F[leftDepth+i],r=F[leftDepth+i+1],b=Number(prefix[i]);
  if(!E.some(e=>e[0]===l&&e[1]===r&&e[2]===b&&e[3]===b))throw Error("fixed prefix missing edge");
  if(l===0)throw Error("empty fixed-right crossing unsupported; shorten root prefix");
  src+="  have h := edge_"+l+"_"+r+"_"+b+" x _ _ h\n";
}
src+="  have hl : LChain x (pairs 0) zeros zeros := rfl\n";
for(let i=0;i<leftDepth;i++)src+="  have hl := edge_left"+i+" x _ _ hl\n";
const lid=F[leftDepth],rid=F[leftDepth+1];
if(pairs(rid).length===0)throw Error("root must enter right half");
src+=rootUn("RChain",rid,"h",right("w"),right("z"),"r");
src+=rootUn("LChain",lid,"hl",left,left,"l");
let ls=0,rs=0,curL=left,curR=right("w"),terms=[],stmts=[];
let seq=schedule(S[lid],S[rid],Number(prefix[0]),0).all[0];
for(let a of seq){
  let ctx="(push "+B(a.b)+" "+(a.d?curL:curR)+")";
  let dst=a.d?"atR "+Q(a.q1)+" "+ctx+" "+curR:"atL "+Q(a.q1)+" "+curL+" "+ctx;
  terms.push("1");stmts.push({proof:"(b := "+dst+") (by cases x <;> rfl)"});
  let p=a.d?++rs:++ls,id=a.d?rid:lid,pre=a.d?"r":"l";
  if(a.d)curR=p===pairs(id).length?right("z"):"rs"+p;
  else curL=p===pairs(id).length?left:"ls"+p;
  let [u,v]=pairs(id)[p-1];if(u!==a.q1)throw Error("root child state mismatch");
  let dest="⟨"+Q(v)+","+curL+","+B(a.b)+","+curR+"⟩",proof="("+pre+"e"+p+" "+ctx+")";
  terms.push(pre+"n"+p);stmts.push({proof:"(b := "+dest+") "+proof,raw:proof});
}
if(!terms.length||ls!==pairs(lid).length||rs!==pairs(rid).length)throw Error("invalid root schedule");
let expr=stmts.at(-1).raw;
for(let i=stmts.length-2;i>=0;i--)expr="(join x "+stmts[i].proof+" "+expr+")";
src+="  refine ⟨"+sum(terms)+", by omega, ?_⟩\n  exact "+expr+"\n\n";
let tail=template.slice(template.indexOf("theorem progress "),template.indexOf("def table (v : V)"));
tail=tail.replaceAll("Box33D18V22M2Language",langName).replaceAll("run x 20","run x "+entry)
  .replaceAll("root []","root "+bits(seed)).replaceAll("n < 20","n < "+entry)
  .replaceAll("20-n",entry+"-n").replaceAll("=20","="+entry)
  .replaceAll("run_add x 20","run_add x "+entry).replaceAll("n-20","n-"+entry)
  .replaceAll("show 20+","show "+entry+"+").replaceAll(") [] "+langName+".seed_good",") "+bits(seed)+" "+langName+".seed_good");
src+=tail+"def table (v : V) : Machine := fun s => match v,s with\n";
for(let q=0;q<6;q++)for(let a=0;a<2;a++){
  let z=T[2*q+a]-1;
  src+="  | .m,("+q+","+B(a)+") => "+(z<0?"none":"some ⟨"+B(z>>1&1)+","+B(z&1)+","+(z>>2)+"⟩")+"\n";
}
src+="  | _,_ => none\n"+template.slice(template.indexOf("def partialTable ")).replaceAll("Box33D18V22M2",moduleName).replaceAll(".m2",".m");
fs.mkdirSync(outDir,{recursive:true});
fs.writeFileSync(path.join(outDir,langName+".lean"),lang);
fs.writeFileSync(path.join(outDir,moduleName+".lean"),src);
console.log("Generated untrusted candidates "+langName+" and "+moduleName+"; kernel audit required.");
