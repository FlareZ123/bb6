#!/usr/bin/env node
(function emitter(){
"use strict";
const fs=require("fs"),path=require("path");
const {check}=require("./verify-moving-pump.js");
const c=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
console.log("finite certificate",check(c));
const out=process.argv[3];fs.mkdirSync(out,{recursive:true});
const ns="BB6.Agent3C1Code22MovingRoot", pre="C1Code22Pump";
const lit=s=>"["+[...s].map(x=>x==="1"?"true":"false").join(",")+"]";
const q=x=>"."+("ABCDEF"[x]);
const hist=h=>"["+Array.from({length:h.length/2},(_,j)=>"("+q(h[2*j]-6)+","+q(h[2*j+1])+")").join(",")+"]";
const write=(name,imports,body)=>fs.writeFileSync(path.join(out,name+".lean"),imports.map(i=>"import "+i).join("\n")+"\n\nnamespace "+ns+"\nopen C9Pair\nopen BB6.Agent13.Box33BinaryCounter (zeros)\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option linter.unusedVariables false\n"+body+"\nend "+ns+"\n");
const pump=s=>"pump "+s.map(x=>"("+lit(x)+")").join(" ");
const wdef=(i)=>"W"+i, fdef=i=>"F"+i;
let dat="def histories : Array (List (Q × Q)) := #[\n"+c.histories.map(hist).join(",\n")+"\n]\ndef H (i : Nat) : List (Q × Q) := (histories[i]?).getD []\n";
dat+=`
def pump (a u b v c : List Bool) (n : Nat) : List Bool :=
  a ++ repeatWord u n ++ b ++ repeatWord v n ++ c

theorem bridge_eq (p x m y s u u' v v' : List Bool) (d e : Bool)
    (h1 : u++x=x++u') (h2 : v++y=y++v') (n : Nat) :
    p ++ (if d then repeatWord u n ++ x else x ++ repeatWord u' n) ++ m ++
      (if e then repeatWord v n ++ y else y ++ repeatWord v' n) ++ s =
    p ++ (if d then x ++ repeatWord u' n else repeatWord u n ++ x) ++ m ++
      (if e then y ++ repeatWord v' n else repeatWord v n ++ y) ++ s := by
  have hx : (if d then repeatWord u n ++ x else x ++ repeatWord u' n) =
      (if d then x ++ repeatWord u' n else repeatWord u n ++ x) := by
    cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      first | exact repeat_slide u u' x h1 n | exact (repeat_slide u u' x h1 n).symm
  have hy : (if e then repeatWord v n ++ y else y ++ repeatWord v' n) =
      (if e then y ++ repeatWord v' n else repeatWord v n ++ y) := by
    cases e <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      first | exact repeat_slide v v' y h2 n | exact (repeat_slide v v' y h2 n).symm
  rw [hx,hy]

theorem bits_pre (u v : List Bool) : pre u (bits v) = bits (u++v) := by
  exact (pre_append u v zeros).symm

theorem bridge_path {w z : List Bool} (h : Path H ${c.start} 0 w z) :
    RChain history (bits w) (bits z) :=
  h.sound zeros zeros (by rfl)

`;
for(let i=0;i<c.words.length;i++)dat+="def "+wdef(i)+" : List Bool := "+lit(c.words[i])+"\n";
for(let i=0;i<c.phase.length;i++)dat+="def "+fdef(i)+" (n : Nat) : List Bool := "+pump(c.phase[i])+" n\n";
write(pre+"Data",["C1Code22MovingChecker"],dat);

const edges=new Map(),edgeModules=[];
function getEdge(t,i){let a=t.path[i],b=t.path[i+1],x=t.x[i],y=t.y[i],key=[a,b,x,y].join(":");if(!edges.has(key))edges.set(key,{name:"edge"+edges.size,a,b,x,y});return edges.get(key).name}
let all=[...c.prefix,...c.transitions.flatMap(t=>t.parts)];for(let t of all)for(let i=0;i<t.x.length;i++)getEdge(t,i);
let es=[...edges.values()];
for(let i=0;i<es.length;i+=72){
 let name=pre+"Edges"+(i/72);edgeModules.push(name);
 write(name,[pre+"Data"],es.slice(i,i+72).map(e=>"theorem "+e.name+" : localCheck (H "+e.a+") (H "+e.b+") "+(e.x==="1"?"true":"false")+" "+(e.y==="1"?"true":"false")+" = true := by\n  change localCheck "+hist(c.histories[e.a])+" "+hist(c.histories[e.b])+" "+(e.x==="1"?"true":"false")+" "+(e.y==="1"?"true":"false")+" = true\n  decide +kernel\n").join("\n"));
}
function pathProof(t,name){
 let chunks=[],s="";
 for(let i=0;i<t.x.length;i+=24){
  let j=Math.min(t.x.length,i+24),term="Path.nil "+t.path[j];
  for(let k=j-1;k>=i;k--)term="Path.cons "+getEdge(t,k)+" ("+term+")";
  let chunk=name+"c"+chunks.length;chunks.push(chunk);
  s+="theorem "+chunk+" : Path H "+t.path[i]+" "+t.path[j]+" "+lit(t.x.slice(i,j))+" "+lit(t.y.slice(i,j))+" :=\n  "+term+"\n";
 }
 let term=chunks.length?chunks.reduceRight((r,a)=>a+".append ("+r+")"):"Path.nil "+t.path[0];
 s+="theorem "+name+" : Path H "+t.path[0]+" "+t.path.at(-1)+" "+lit(t.x)+" "+lit(t.y)+" :=\n  "+term+"\n";
 return s;
}
let proofMods=[];
for(let i=0;i<48;i+=4){
 let name=pre+"Prefix"+(i/4),body="";
 for(let j=i;j<i+4;j++){
 let t=c.prefix[j],pn="prefixPath"+j,opad=3+t.y.length-c.words[j+1].length;
 body+=pathProof(t,pn);
 body+="theorem prefix"+j+" : ∃ z, pre [true,false,true] z = bits ("+wdef(j+1)+") ∧ RChain history (bits ("+wdef(j)+")) z := by\n"+
 "  have hr := bridge_path "+pn+"\n"+
 "  change RChain history (bits ("+wdef(j)+" ++ List.replicate "+c.pad+" false)) (bits "+lit(t.y)+") at hr\n"+
 "  rw [pre_zero_pad] at hr\n"+
 "  refine ⟨bits "+lit(t.y)+", ?_, hr⟩\n"+
 "  rw [bits_pre]\n"+
 "  change bits ("+wdef(j+1)+" ++ List.replicate "+opad+" false) = bits ("+wdef(j+1)+")\n"+
 "  exact pre_zero_pad _ _\n";
 }
 proofMods.push(name);write(name,edgeModules,body);
}
function bridgeProof(g,name,A,B){
 let args=[g.p,g.x,g.m,g.y,g.s,g.u,g.up,g.v,g.vp].map(s=>"("+lit(s)+")").join(" ");
 return "theorem "+name+" (n : Nat) : "+pump(A)+" n = "+pump(B)+" n := by\n"+
 "  have h := bridge_eq "+args+" "+g.d+" "+g.e+" (by decide +kernel) (by decide +kernel) n\n"+
 "  simp only [Bool.false_eq_true,ite_false,ite_true,List.append_assoc,List.cons_append,List.nil_append] at h\n"+
 "  simpa only [pump,List.append_assoc,List.cons_append,List.nil_append] using h\n";
}
for(let i=0;i<18;i++){
 let t=c.transitions[i],name=pre+"Phase"+i,body="",names=t.parts.map((_,j)=>"phasePath"+i+"s"+j);
 for(let j=0;j<5;j++)body+=pathProof(t.parts[j],names[j]);
 body+=bridgeProof(t.bx,"phaseX"+i,t.xs,t.cx);
 body+=bridgeProof(t.by,"phaseY"+i,t.ys,t.cy);
 let next=(i+1)%18,n2=i===17?"(n+1)":"n",ys=t.parts.map(x=>x.y);
 body+="theorem phase"+i+" (n : Nat) : ∃ z, pre [true,false,true] z = bits ("+fdef(next)+" "+n2+") ∧ RChain history (bits ("+fdef(i)+" n)) z := by\n"+
 "  have h := "+names[0]+".append (("+names[1]+".repeat n).append ("+names[2]+".append (("+names[3]+".repeat n).append "+names[4]+")))\n"+
 "  have hp : Path H "+c.start+" 0 ("+pump(t.xs)+" n) ("+pump(ys)+" n) := by\n"+
 "    simpa only [pump,List.append_assoc] using h\n"+
 "  have hr := bridge_path hp\n"+
 "  rw [phaseX"+i+"] at hr\n"+
 "  have hx : "+pump(t.cx)+" n = "+fdef(i)+" n ++ List.replicate "+c.pad+" false := by\n"+
 "    simp only ["+fdef(i)+",pump,List.append_assoc,List.cons_append,List.nil_append] <;> rfl\n"+
 "  rw [hx,pre_zero_pad] at hr\n"+
 "  refine ⟨bits ("+pump(ys)+" n), ?_, hr⟩\n"+
 "  rw [bits_pre]\n"+
 "  have hy : [true,false,true] ++ "+pump(ys)+" n = "+pump(t.ys)+" n := by\n"+
 "    simp only [pump,List.append_assoc,List.cons_append,List.nil_append] <;> rfl\n"+
 "  rw [hy,phaseY"+i+"]\n"+
 "  have hz : "+pump(t.cy)+" n = "+fdef(next)+" "+n2+" ++ List.replicate "+t.opad+" false := by\n"+
 "    simp only ["+fdef(next)+",pump,repeatWord,List.append_assoc,List.cons_append,List.nil_append] <;> rfl\n"+
 "  rw [hz,pre_zero_pad]\n";
 proofMods.push(name);write(name,edgeModules,body);
}
let last="inductive PumpGood : Stream → Prop where\n";
for(let i=0;i<48;i++)last+="  | pre"+i+" : PumpGood (bits "+wdef(i)+")\n";
for(let i=0;i<18;i++)last+="  | phase"+i+" (n : Nat) : PumpGood (bits ("+fdef(i)+" n))\n";
last+=`
theorem advance_pump {w target : Stream}
    (h : ∃ z, pre [true,false,true] z = target ∧ RChain history w z)
    (ht : PumpGood target) :
    ∃ z, PumpGood (pre [true,false,true] z) ∧ RChain history w z := by
  obtain ⟨z,hz,hr⟩ := h
  exact ⟨z,hz.symm ▸ ht,hr⟩

theorem pump_progress : ∀ w, PumpGood w → ∃ z, PumpGood (pre [true,false,true] z) ∧ RChain history w z := by
  intro w h
  cases h with
`;
for(let i=0;i<48;i++)last+="  | pre"+i+" => exact advance_pump prefix"+i+" "+(i===47?"(PumpGood.phase0 0)":"PumpGood.pre"+(i+1))+"\n";
for(let i=0;i<18;i++)last+="  | phase"+i+" n => exact advance_pump (phase"+i+" n) (PumpGood.phase"+((i+1)%18)+" "+(i===17?"(n+1)":"n")+")\n";
last+=`
open BB6Coverage
theorem pump_cover : Cover NeverHalts BB6.Agent3C1Code22.machine :=
  cover_of_invariant PumpGood PumpGood.pre0 pump_progress
theorem pump_never (m : Machine) (hm : compatible BB6.Agent3C1Code22.machine m) : NeverHalts m :=
  pump_cover.sound m hm
#print axioms pump_cover
#print axioms pump_never
`;
write(pre+"Cover",proofMods,last);
console.log("wrote",1+edgeModules.length+proofMods.length+1,"modules;",edges.size,"distinct local checks");
})();
