#!/usr/bin/env node
// Untrusted discovery; emitted Lean proof checks every step and sweep.
// node generate_zero_lf_finite.cjs > ../agent1-multiparent-cut/Raw133E0RE0LFFinite.lean
function generate(){
const table="1RB0LD1RC0RB0RD0RA1LE1LB0RE0LF1LA---",tr=table.match(/.../g);
function step(s){let [q,a,l,r]=s,t=tr[2*q+a];if(t==="---")return null;let w=BigInt(t[0]),n=t.charCodeAt(2)-65;return t[1]==="R"?[n,Number(r&1n),(l<<1n)|w,r>>1n]:[n,Number(l&1n),l>>1n,(r<<1n)|w];}
function motifs(s){let [q,a,l,r]=s;let cur=s;let write=[],read=[],out=[];let d=tr[q*2+a][1];if(!d)return out;for(let k=1;k<=12;k++){let t=tr[cur[0]*2+cur[1]];if(t==="---"||t[1]!==d)break;write.push(Number(t[0]));cur=step(cur);read.push(cur[1]);if(cur[0]===q&&cur[1]===a){let I=read.slice(),O=write.slice().reverse();let inp=d==="R"?r:l;let pattern=I.reduce((x,b,j)=>x+(BigInt(b)<<BigInt(j)),0n);if(pattern===0n)continue;let mask=(1n<<BigInt(k))-1n,n=0;while((inp&mask)===pattern){n++;inp>>=BigInt(k)}if(n>1)out.push({q,a,d,k,I,O,n,cost:n*k});}}return out;}
let s=[0,0,0n,0n],n=0,steps=[],found=new Map(),plain=0,primitive=0,swept=0;let mx=0;
while(tr[2*s[0]+s[1]]!=="---"){if(n>120000)throw Error("unexpected trace");let ms=motifs(s).sort((a,b)=>b.cost-a.cost),m=ms[0];if(m&&m.cost>=8){if(plain){steps.push({prim:plain});plain=0;}let key=JSON.stringify([m.q,m.a,m.d,m.k,m.I,m.O]);let id=found.get(key);if(id===undefined){id=found.size;found.set(key,id)}steps.push({sweep:id,n:m.n});swept+=m.cost;mx=Math.max(mx,m.n);for(let i=0;i<m.cost;i++)s=step(s);n+=m.cost;}else{s=step(s);n++;plain++;primitive++;}}
if(plain)steps.push({prim:plain});
if(n!==119675||s[0]!==5||s[1]!==1||found.size!==3||swept!==117204||steps.length!==1127)throw Error("unexpected census");
let lines=["import PackedAction122","import Run0LastHole","","set_option maxRecDepth 100000","set_option maxHeartbeats 0","","namespace BB6Generated.Raw133E0RE0LFFinite","open BB6Coverage BB6Coverage.Agent31Pump BB6Coverage.Agent29PackedRun BB6.Agent13BlankDelay","","/-- Literal "+table+". Only F1 is unassigned. -/","def sourceTable : PartialMachine := fun s =>","  match s.1.val,s.2 with"];
for(let j=0;j<12;j++){let t=tr[j];if(t==="---")continue;lines.push(`  | ${j>>1},${!!(j&1)} => some (some ⟨${t[0]==="1"},${t[1]==="R"},${t.charCodeAt(2)-65}⟩)`);}lines.push("  | _,_ => none","");
const bits=x=>"["+x.map(b=>String(!!b)).join(",")+"]",motifList=[...found.keys()].map(JSON.parse);
for(let i=0;i<motifList.length;i++){let [q,a,d,k,I,O]=motifList[i];lines.push(`private def m${i} : Motif := ⟨${q},${k},${d==="R"},${bits([a])},[],${bits(I)},${bits(O)}⟩`,`private theorem m${i}_ok : (m${i}).Valid sourceTable := by`,`  refine ⟨by decide,by decide,?_⟩`,`  intro L R`,`  rfl`,"");}
const packed=z=>`⟨${z[0]},${(2n*z[2]+BigInt(z[1])).toString()},${z[3].toString()}⟩`;
let z=[0,0,0n,0n],elapsed=0;
lines.push("private theorem join_eq {n k t : Nat} {a b c : PZ}\n    (h : prun sourceTable n a = some b) (g : prun sourceTable k b = some c)\n    (ht : n+k=t) : prun sourceTable t a = some c := by\n  subst t\n  exact pjoin h g","");
lines.push(`private def c0 : PZ := ${packed(z)}`);
for(let i=0;i<steps.length;i+=24){let idx=Math.floor(i/24),part=steps.slice(i,i+24),cost=0;for(let ac of part){let c=ac.prim??(motifList[ac.sweep][3]*ac.n);cost+=c;for(let j=0;j<c;j++){z=step(z);if(!z)throw Error("unexpected undefined step");}}
lines.push(`private def c${idx+1} : PZ := ${packed(z)}`,`private def acts${idx} : List (Action sourceTable) := [${part.map(ac=>ac.prim!==undefined?`.prim ${ac.prim}`:`.sweep m${ac.sweep} m${ac.sweep}_ok ${ac.n}`).join(", ")}]`,`private theorem checked${idx} : runActions acts${idx} c${idx} = some c${idx+1} := by decide +kernel`,`private theorem cost${idx} : actionsCost acts${idx} = ${cost} := rfl`,`private theorem seg${idx} : prun sourceTable ${cost} c${idx} = some c${idx+1} := by`,`  simpa only [cost${idx}] using runActions_sound acts${idx} c${idx} c${idx+1} checked${idx}`);
elapsed+=cost;lines.push(`private theorem reach${idx+1} : prun sourceTable ${elapsed} c0 = some c${idx+1} := ${idx===0?`seg${idx}`:`join_eq reach${idx} seg${idx} (by decide)`}`,"");}
let last=Math.ceil(steps.length/24);
lines.push(`theorem reached : prun sourceTable 119675 ⟨0,0,0⟩ = some c${last} := reach${last}`,"",`private theorem reached_unpacked : ∃ z, run0 sourceTable 119675 ⟨0,[],[]⟩ = some z ∧ (z.q,z.l.headD false) = (5,true) := by`,`  have H := (enc_run sourceTable 119675 ⟨0,[],[]⟩).trans reached`,`  cases h : run0 sourceTable 119675 ⟨0,[],[]⟩ with`,`  | none => simp [h] at H`,`  | some z =>`,`    have he : enc z = c${last} := Option.some.inj (by simpa [h] using H)`,`    have hq : z.q = 5 := congrArg PZ.q he`,`    have hl : pack z.l = 1 := congrArg PZ.l he`,`    have hb : z.l.headD false = true := by rw [← pack_head_eq,hl]; rfl`,`    exact ⟨z,rfl,by rw [hq,hb]⟩`,"",
"private theorem rest (s : Slot) (hs : s ≠ (5,true)) : ∃ mv, sourceTable s = some (some mv) := by","  rcases s with ⟨q,b⟩","  have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega","  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl","  all_goals cases b","  all_goals first | exact False.elim (hs rfl) | exact ⟨_,rfl⟩","",
"theorem halter_exact (m : Machine) (hm : compatible sourceTable m) (k : Nat) (hk : HaltsAfter m k) : k = 119675 := by","  obtain ⟨z,h,hs⟩ := reached_unpacked","  exact BB6.Agent7Run0LastHole.halter_exact sourceTable 119675 z h (by rw [hs]; exact rest) m hm k hk","",
"theorem safe (m : Machine) (hm : compatible sourceTable m) : WeightedBound 120000 m := by","  obtain ⟨z,h,hs⟩ := reached_unpacked","  exact BB6.Agent7Run0LastHole.bound sourceTable 119675 120000 z h (by decide) (by rw [hs]; exact rest) (by decide) m hm","",
"#print axioms halter_exact","#print axioms safe","end BB6Generated.Raw133E0RE0LFFinite","");
return {source:lines.join("\n"),stats:{n,primitive,swept,actions:steps.length,groups:last,motifs:motifList,maxRepeat:mx,final:[z[0],z[1],z[2].toString(),z[3].toString()]}};
}
const result=generate();process.stdout.write(result.source);console.error(JSON.stringify(result.stats));
