function emit(data){
const bits=w=>"["+Array.from(w,b=>b==="1"?"true":"false").join(",")+"]";
const lit=w=>w.endsWith("?")?(w.length===1?"Y":bits(w.slice(0,-1))+" ++ Y"):bits(w);
const expr=w=>!w?"[]":w.split(".").filter(Boolean).map(x=>{const [p,a,b]=x.split(":");return a===undefined?lit(p):`rep ${bits(p)} n`}).join(" ++ ");
const cfg=z=>{const[q,l,r]=z.split("/");return `⟨${q},${expr(l)},${expr(r)}⟩`};
const norm="List.nil_append,List.append_nil,List.append_assoc,List.cons_append";
const one=w=>{const a=w.split("."),i=a.findIndex(x=>x.includes(":"));if(i<0||a.filter(x=>x.includes(":")).length!==1)throw Error("single repeat");return [a.slice(0,i).join(""),a[i].split(":")[0],a.slice(i+1).join("")]};
function equal(a,b){if(a===b)return "  rfl";let [u,X,v]=one(a),[U,Z,V]=one(b),rev=false;if(!U.startsWith(u)){if(!u.startsWith(U))throw Error("prefix");[u,X,v,U,Z,V]=[U,Z,V,u,X,v];rev=true}let W=U.slice(u.length);if(v!==W+V||X+W!==W+Z)throw Error("conjugacy");return `${rev?"  symm\n":""}  simpa only [${norm}] using (extendPrefix ${bits(u)} ${bits(X)} ${bits(Z)} ${bits(W)} (${lit(V)}) (by rfl) n)`}
const {P,Q,T0,T1,tasks}=data;
let out=`import F412Partition\nimport PumpWord\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace BB6.Agent26F412F1Doubling\nopen BB6Coverage BB6.Agent13BlankDelay BB6.Agent26F412Graft BB6Coverage.Agent31Pump BB6.Agent26PumpWord\n\ndef p : PartialMachine := refine (refine (refine (fChild (5 : Fin 9) ⟨true,true,3⟩) (1,true) (some ⟨false,true,2⟩)) (4,true) (some ⟨false,true,4⟩)) (5,false) (some ⟨false,true,0⟩)\n`;
for(let a of tasks){let Y=a.label==="move",args=Y?"(n : Nat) (Y : List Bool)":"(n : Nat)",pars=Y?"n Y":"n",z=a.src,costs=[];
for(let [i,[s,zz]]of a.stages.entries()){let cost,proof;if(/^\d+$/.test(s)){cost=s;proof="by rfl"}else{let[d,lp,rp,I,O,c,L,R]=s.split("/"),[P]=I.split(":");cost=`${c}*n`;proof=`by\n  have h := sweep${d} p ${z.split("/")[0]} ${bits(lp)} ${bits(rp)} ${bits(P)} ${bits(O)} ${c}\n    (by intro l r; rfl) n (${expr(L)}) (${expr(R)})\n  simpa only [${norm}] using h`}
out+=`\ntheorem ${a.label}_${i} ${args} : run0 p (${cost}) ${cfg(z)} = some ${cfg(zz)} := ${proof}\n`;costs.push(cost);z=zz}
let h=`(${a.label}_0 ${pars})`;for(let i=1;i<a.stages.length;i++)h=`(join0 ${h} (${a.label}_${i} ${pars}))`;
let actual=z.split("/")[1],target=a.dst.split("/")[1];out+=`\ntheorem ${a.label}_word ${args} : ${expr(actual)} = ${expr(target)} := by\n${equal(actual,target)}\n`;
out+=`\ntheorem ${a.label}_all ${args} : run0 p (${a.cost[1]}*n+${a.cost[0]}) ${cfg(a.src)} = some ${cfg(a.dst)} := by\n  have h := ${h}\n  rw [${a.label}_word ${pars}] at h\n  rw [show ${a.cost[1]}*n+${a.cost[0]}=${costs.join("+")} by omega]\n  exact h\n`;
}
const {R}=data;const [pc,mc,rc]=tasks.map(a=>`${a.cost[1]}*n+${a.cost[0]}`);
out+=`
def W (n : Nat) : Z0 := ⟨5,${bits(P+"00011101"+R.repeat(2))} ++ rep ${bits(R)} n,[]⟩
def C (j k : Nat) : Z0 := ⟨5,${bits(P)} ++ rep ${bits(P.repeat(2))} (15+2*j) ++ rep ${bits(Q)} k ++ ${bits("101")},[]⟩
theorem prefix_rule (n : Nat) : run0 p (${pc}) (W n) = some (C 0 n) := by
  have h := prefix_all n
  simpa only [W,C,rep,${norm}] using h
theorem advance (j k : Nat) : run0 p (${mc.replaceAll("n","(15+2*j)")}) (C j (k+1)) = some (C (j+1) k) := by
  have h := move_all (15+2*j) (rep ${bits(Q)} k ++ ${bits("101")})
  simp only [C,show 15+2*(j+1)=(15+2*j)+2 by omega]
  simpa only [rep,${norm}] using h
theorem reset (j : Nat) : run0 p (${rc.replaceAll("n","(15+2*j)")}) (C j 0) = some (W (15+2*j)) := by
  simpa only [C,W,rep,${norm}] using reset_all (15+2*j)
inductive Phase where
  | waiting (n : Nat)
  | sweeping (j k : Nat)
def phase : Nat → Phase
  | 0 => .waiting 11
  | i+1 => match phase i with
    | .waiting n => .sweeping 0 n
    | .sweeping j 0 => .waiting (15+2*j)
    | .sweeping j (k+1) => .sweeping (j+1) k
def family (i : Nat) : Z0 := match phase i with
  | .waiting n => W n
  | .sweeping j k => C j k
def cost (i : Nat) : Nat := match phase i with
  | .waiting n => ${pc}
  | .sweeping j 0 => ${rc.replaceAll("n","(15+2*j)")}
  | .sweeping j (_+1) => ${mc.replaceAll("n","(15+2*j)")}
theorem entry : run0 p 3012 ⟨0,[],[]⟩ = some (family 0) := by decide
theorem growth (i : Nat) : run0 p (cost i) (family i) = some (family (i+1)) := by
  unfold family cost
  cases h : phase i with
  | waiting n => simpa [phase,h] using prefix_rule n
  | sweeping j k =>
    cases k with
    | zero => simpa [phase,h] using reset j
    | succ k => simpa [phase,h] using advance j k
theorem cost_pos (i : Nat) : 0 < cost i := by
  unfold cost
  cases h : phase i with
  | waiting n => simp
  | sweeping j k => cases k <;> simp <;> omega
theorem never (m : Machine) (hm : compatible p m) : NeverHalts m :=
  never_of_growth p family 3012 cost entry cost_pos growth m hm
#print axioms never
end BB6.Agent26F412F1Doubling
`;
return out;
}

if(typeof module!=="undefined"){module.exports=emit;if(require.main===module){const fs=require("node:fs");fs.writeFileSync(process.argv[3]||"F412F1Doubling.lean",emit(JSON.parse(fs.readFileSync(process.argv[2]||"F412F1DoublingWitness.json","utf8"))));}}
