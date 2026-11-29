function emit(tasks){
 const bits=w=>"["+Array.from(w,b=>b==="1"?"true":"false").join(",")+"]";
 const parts=w=>w?w.split(".").filter(Boolean):[];
 const expr=w=>parts(w).map(x=>{let [P,v]=x.split(":");return v?`rep ${bits(P)} ${v}`:bits(P)}).join(" ++ ")||"[]";
 const cfg=z=>{let[q,l,r]=z.split("/");return `⟨${q},${expr(l)},${expr(r)}⟩`};
 const mv=m=>`⟨${m[0]==="1"},${m[1]==="R"},${"ABCDEF".indexOf(m[2])}⟩`;
 const trans=key=>{let t=key.match(/.{3}/g),p=`fChild (5 : Fin 9) ${mv(t[11])}`;for(let j of [1,3,9,10])if(t[j]!=="---")p=`refine (${p}) (${j>>1},${!!(j&1)}) (some ${mv(t[j])})`;return p};
 const norm="List.nil_append,List.append_nil,List.append_assoc,List.cons_append";
 const one=w=>{let ps=parts(w),i=ps.findIndex(x=>x.includes(":"));if(i<0)return null;if(ps.filter(x=>x.includes(":")).length!==1)throw Error("single repeat expected");let [P,v]=ps[i].split(":");return [ps.slice(0,i).join(""),P,v,ps.slice(i+1).join("")]};
 function eq1(a,b){if(a===b)return "  rfl";let A=one(a),B=one(b);if(!A&&!B){if(parts(a).join("")!==parts(b).join(""))throw Error("fixed mismatch");return "  rfl"}if(!A||!B)throw Error("var mismatch");let[u,X,n,t]=A,[u2,Y,n2,t2]=B,reverse=false;if(n!==n2)throw Error("different variables");if(!u2.startsWith(u)){if(!u.startsWith(u2))throw Error("prefix");[u,u2,X,Y,t,t2]=[u2,u,Y,X,t2,t];reverse=true}let W=u2.slice(u.length);if(t!==W+t2||X+W!==W+Y)throw Error("conjugacy");return `${reverse?"  symm\n":""}  simpa only [${norm}] using (extendPrefix ${bits(u)} ${bits(X)} ${bits(Y)} ${bits(W)} ${bits(t2)} (by rfl) ${n})`;}
 function equality(a,b){let count=w=>parts(w).filter(x=>x.includes(":")).length;if(count(a)<=1)return eq1(a,b);let cuts=w=>{let ps=parts(w),ii=ps.map((x,i)=>x.includes(":")?i:-1).filter(i=>i>=0);if(ii.length!==2)throw Error("two repeats");let [i,j]=ii,mid=ps.slice(i+1,j).join(""),pre=ps.slice(0,i).join(""),suf=ps.slice(j+1).join(""),join=(...x)=>x.filter(Boolean).join(".");return Array.from({length:mid.length+1},(_,k)=>[join(pre,ps[i],mid.slice(0,k)),join(mid.slice(k),ps[j],suf)])};for(let[x,y]of cuts(a))for(let[u,v]of cuts(b)){try{let ha=eq1(x,u),hb=eq1(y,v);let ind=s=>s.split("\n").map(x=>"  "+x).join("\n");return `  have ha : ${expr(x)} = ${expr(u)} := by\n${ind(ha)}\n  have hb : ${expr(y)} = ${expr(v)} := by\n${ind(hb)}\n  calc\n    ${expr(a)} = (${expr(x)}) ++ (${expr(y)}) := by simp only [${norm}]\n    _ = (${expr(u)}) ++ (${expr(v)}) := by rw [ha,hb]\n    _ = ${expr(b)} := by simp only [${norm}]`}catch(e){}}throw Error("no partition")}
 let src=`import F412Partition
import PumpWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace BB6.Agent26F412F1TwoCounter
open BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent26PumpWord
`;
 for(let a of tasks){
 src+=`\nnamespace ${a.name}\ndef p : PartialMachine := ${trans(a.key)}\ndef C (n k : Nat) : Z0 := ⟨5,${bits(a.prefix)} ++ rep ${bits(a.P)} n ++ rep ${bits(a.Q)} k ++ ${bits(a.suffix)},[]⟩\n`;
 for(let [mode,d] of [["move",a.move],["reset",a.reset]]){
 const pars=mode==="move"?"(n k : Nat)":"(n : Nat)",args=mode==="move"?"n k":"n";let z=d.src,costs=[];
 for(let [i,[s,zz]] of d.stages.entries()){let cost,proof;if(/^\d+$/.test(s)){cost=s;proof="by rfl"}else{let[dir,lp,rp,I,O,c,L,R]=s.split("/"),[P,v]=I.split(":");cost=`${c}*${v}`;proof=`by\n  have h := sweep${dir} p ${z.split("/")[0]} ${bits(lp)} ${bits(rp)} ${bits(P)} ${bits(O)} ${c}\n    (by intro l r; rfl) ${v} (${expr(L)}) (${expr(R)})\n  simpa only [${norm}] using h`}src+=`\ntheorem ${mode}${i} ${pars} : run0 p (${cost}) ${cfg(z)} = some ${cfg(zz)} := ${proof}\n`;costs.push(cost);z=zz}
 const actual=z.split("/")[1],target=d.dst.split("/")[1];src+=`\ntheorem ${mode}_word ${pars} : ${expr(actual)} = ${expr(target)} := by\n${equality(actual,target)}\n`;
 let h=`(${mode}0 ${args})`;for(let i=1;i<d.stages.length;i++)h=`(join0 ${h} (${mode}${i} ${args}))`;
 let costsum=costs.join("+"),cost=mode==="move"?a.moveCost:a.resetCost;
 if(mode==="move"){
 src+=`\ntheorem advance (n k : Nat) : run0 p (${cost}) (C n (k+1)) = some (C (n+1) k) := by\n  have h := ${h}\n  rw [move_word n k] at h\n  rw [show ${cost}=${costsum} by omega]\n  simpa only [C,rep,${norm}] using h\n`;
 }else{
 src+=`\ntheorem reset_norm (n : Nat) : (C 0 (${a.mul}*n+${a.add})).l = ${expr(target)} := by\n  change ${bits(a.prefix)} ++ rep ${bits(a.Q)} (${a.mul}*n+${a.add}) ++ ${bits(a.suffix)} = ${expr(target)}\n  simpa only [${norm}] using (expand ${bits(a.prefix)} ${bits(a.Q)} ${bits(a.suffix)} ${a.mul} ${a.add} n)\n\ntheorem reset_all (n : Nat) : run0 p (${cost}) (C n 0) = some (C 0 (${a.mul}*n+${a.add})) := by\n  have h := ${h}\n  rw [reset_word n, ← reset_norm n] at h\n  rw [show ${cost}=${costsum} by omega]\n  simpa only [C,rep,${norm}] using h\n`;
 }
 }
 src+=`\ndef pair : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 => let (a,b) := pair n; match b with | 0 => (0,${a.mul}*a+${a.add}) | b+1 => (a+1,b)
def family (n : Nat) := C (pair n).1 (pair n).2
def cost (n : Nat) := let (a,b) := pair n; if b=0 then ${a.resetCost.replaceAll("n","a")} else ${a.moveCost.replaceAll("n","a")}
theorem entry : run0 p ${a.entry} ⟨0,[],[]⟩ = some (family 0) := by decide
theorem growth (n : Nat) : run0 p (cost n) (family n) = some (family (n+1)) := by
  unfold family cost
  cases h : pair n with
  | mk a b => cases b with
    | zero => simpa [pair,h] using reset_all a
    | succ b => simpa [pair,h] using advance a b
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family ${a.entry} cost entry (by intro n; unfold cost; cases h : pair n; simp only; split <;> omega) growth m hm
#print axioms never
end ${a.name}
`;
 }
 return src+"\nend BB6.Agent26F412F1TwoCounter\n";
}
if (typeof module !== "undefined") {module.exports=emit;if(require.main===module){const fs=require("node:fs");let a=JSON.parse(fs.readFileSync(process.argv[2]||"F412F1TwoCounterWitnesses.json","utf8"));fs.writeFileSync(process.argv[3]||"F412F1TwoCounter.lean",emit(a));}}
